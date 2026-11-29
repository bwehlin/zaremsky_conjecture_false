import ZaremskyHighFlatObstruction
import ZaremskyHighDenominators
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

namespace Zaremsky.SparseBaseline

open scoped BigOperators
open Zaremsky.Fourier Zaremsky.HighFlatObstruction

abbrev Coord := Fin 14

/-- Encode the Boolean word that is true except on the omitted coordinates. -/
def om (S : Finset Coord) : Word := List.ofFn (fun i => decide (i ∉ S))

def gen (i : Coord) : Word := om {i}

theorem om_mem (S : Finset Coord) : om S ∈ labels := by
  simpa [om, labels] using mem_words_of_length (om S)

private theorem om_inj : Function.Injective om := by
  intro S T h
  have he := List.ofFn_injective h
  ext i
  have hh := congrFun he i
  by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp_all

private theorem bits_ofFn {n : Nat} (f : Fin n → Bool) :
    bits (List.ofFn f) = ∑ i, (f i).toNat := by
  induction n with
  | zero => simp [List.ofFn_zero, bits]
  | succ n ih => rw [List.ofFn_succ, bits, Fin.sum_univ_succ, ih]

theorem bits_om (S : Finset Coord) : bits (om S) = 14 - S.card := by
  rw [om, bits_ofFn]
  have h (i : Coord) : (decide (i ∉ S)).toNat = if i ∉ S then 1 else 0 := by
    by_cases h : i ∈ S <;> simp [h]
  simp_rw [h]
  rw [← Finset.card_filter]
  have he : Finset.univ.filter (fun i => i ∉ S) = Sᶜ := by ext i; simp
  rw [he, Finset.card_compl, Fintype.card_fin]

theorem xor_ofFn {n : Nat} (f g : Fin n → Bool) :
    xorWord (List.ofFn f) (List.ofFn g) = List.ofFn (fun i => xor (f i) (g i)) := by
  induction n with
  | zero => simp [List.ofFn_zero, xorWord]
  | succ n ih => simp only [List.ofFn_succ, xorWord, ih]

private theorem cross_gen (i j k : Coord) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cross (gen i) (gen j) (gen k) = om {i,j,k} := by
  simp only [cross, gen, om, xor_ofFn]
  apply congrArg List.ofFn
  funext a
  by_cases hi : a = i
  · subst a
    simp [hij, hik]
  · by_cases hj : a = j
    · subst a
      simp [hi, hjk]
    · by_cases hk : a = k
      · subst a
        simp [hi, hj]
      · simp [hi,hj,hk]

private theorem bits_gen (i : Coord) : bits (gen i) = 13 := by
  simp [gen, bits_om]

private theorem bits_cross (i j k : Coord) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bits (cross (gen i) (gen j) (gen k)) = 11 := by
  rw [cross_gen i j k hij hik hjk, bits_om]
  simp [Finset.card_insert_of_notMem, hij,hik,hjk]

private theorem bits_origin : bits FlatRemoval.origin = 0 := by decide

private theorem w_gen (i : Coord) : w (gen i) = -1 := by
  simp only [w, fullWeight, bits_gen]
  decide

private theorem w_cross (i j k : Coord) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    w (cross (gen i) (gen j) (gen k)) = 0 := by
  simp only [w, fullWeight, bits_cross i j k hij hik hjk]
  decide

/-- A spike at one nonzero word does not affect the first and third
moments around some generator. At most three coordinates can be touched
by an omitted-set pattern of the form used in these tests. -/
private theorem untouched (t : Word) :
    ∃ c : Coord, gen c ≠ t ∧ ∀ i j, c ≠ i → c ≠ j → i ≠ j →
        cross (gen c) (gen i) (gen j) ≠ t := by
  classical
  by_cases h : ∃ S : Finset Coord, S.card ≤ 3 ∧ om S = t
  · obtain ⟨S,hS, rfl⟩ := h
    have hc : S.card < (Finset.univ : Finset Coord).card := by
      simp
      omega
    obtain ⟨c,_,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    refine ⟨c, ?_, ?_⟩
    · intro h
      have he := om_inj h
      exact hn (he ▸ Finset.mem_singleton_self c)
    · intro i j hci hcj hij h
      rw [cross_gen c i j hci hcj hij] at h
      have he := om_inj h
      exact hn (he ▸ Finset.mem_insert_self _ _)
  · refine ⟨0, fun hh => h ⟨{0}, by simp, hh⟩, ?_⟩
    intro i j hci hcj hij hh
    rw [cross_gen _ _ _ hci hcj hij] at hh
    exact h ⟨{0,i,j}, by simp [Finset.card_insert_of_notMem, hci,hcj,hij], hh⟩

/-- A parity-preserving diagonal-two baseline supported in at most
two physical words cannot be dominated by any capped candidate. -/
theorem no_sparse_baseline (f b : Word → Int) (t : Word)
    (hf : f FlatRemoval.origin = 6) (hb : b FlatRemoval.origin = 2)
    (hp : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (he : ∀ a ∈ labels, b a % 2 = 0)
    (hsupp : ∀ a, a ≠ FlatRemoval.origin → a ≠ t → b a = 0) :
    ¬ ∀ a ∈ labels, walsh b a ≤ walsh f a := by
  intro hdom
  obtain ⟨c,hct,hcross⟩ := untouched t
  let r : Word → Int := fun x => f x - b x
  have h0 : r FlatRemoval.origin = 4 := by simp [r,hf,hb]
  have hn (a : Word) (ha : a ∈ labels) : 0 ≤ walsh r a := by
    rw [show walsh r a = walsh f a - walsh b a from walsh_sub _ _ _ ha]
    exact sub_nonneg.mpr (hdom a ha)
  have hq (a : Word) (ha : a ∈ labels) : walsh r a % 4096 = 0 := by
    rw [show walsh r a = walsh f a - walsh b a from walsh_sub _ _ _ ha]
    exact FlatRemoval.removal_congruence f b hf hb hp he hdom a ha
  have hv : gen c ∈ labels := om_mem _
  have hvs : gen c ≠ FlatRemoval.origin := by
    intro h
    have := congrArg bits h
    rw [bits_gen,bits_origin] at this
    omega
  have hr : r (gen c) = f (gen c) := by simp [r, hsupp _ hvs hct]
  have hfo : f (gen c) = 1 ∨ f (gen c) = -1 := by
    have h := hp _ hv
    have hg := hcap _ hv
    rw [w_gen] at h hg
    have ha : max (-1 : Int) (-(-1)) = 1 := by decide
    rw [ha] at hg
    omega
  let I := {i : Coord // i ≠ c}
  let u : I → Word := fun i => gen i.val
  have hu (i : I) : u i ∈ labels := om_mem _
  have hg (i j : I) (hij : i ≠ j) : r (cross (gen c) (u i) (u j)) = 0 := by
    have hci := Ne.symm i.property
    have hcj := Ne.symm j.property
    have hij' : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    change r (cross (gen c) (gen i.val) (gen j.val)) = 0
    let x := cross (gen c) (gen i.val) (gen j.val)
    have hx : x ∈ labels := ResidualSamples.xor_mem _ _ (ResidualSamples.xor_mem _ _ hv (hu i)) (hu j)
    have hxo : x ≠ FlatRemoval.origin := by
      intro h
      have hh := congrArg bits h
      change bits (cross _ _ _) = _ at hh
      rw [bits_cross _ _ _ hci hcj hij', bits_origin] at hh
      omega
    have hbx := hsupp x hxo (hcross _ _ hci hcj hij')
    have hwx : w x = 0 := w_cross _ _ _ hci hcj hij'
    have hc := hcap x hx
    rw [hwx] at hc
    have hz : f x = 0 := by simpa using le_antisymm hc.2 hc.1
    change f x - b x = 0
    rw [hz,hbx]
    decide
  have hc := no_large_diagonal_block r h0 hn hq (gen c) hv (f (gen c)) hfo hr u hu hg
  have hi : Fintype.card I = 13 := by
    change Fintype.card {i : Coord // ¬ i = c} = 13
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  omega

private def bitMask (cs : List Int) : Word := cs.map (fun a => decide (a % 2 = 1))

private theorem bitMask_parity (cs : List Int) (x : Word) :
    (dot x (bitMask cs)).toNat = (bitLinear cs x) % 2 := by
  induction cs generalizing x with
  | nil => cases x <;> simp [bitMask, dot, bitLinear]
  | cons c cs ih =>
    cases x with
    | nil => rfl
    | cons a x =>
      have hh := ih x
      have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
      have hh' : dot (a :: x) (bitMask (c :: cs)) =
          xor (a && decide (c % 2 = 1)) (dot x (bitMask cs)) := rfl
      rw [hh']
      rcases hc with hc | hc <;> cases a <;> cases hd : dot x (bitMask cs) <;>
        simp [hd, Bool.toNat] at hh <;>
        simp [hc, bitLinear, Bool.toNat] <;> omega

private theorem mask_cut (b : Int) (cs : List Int) (x : Word) :
    (b + bitLinear cs x) % 2 = 1 ↔ dot x (bitMask cs) = decide (b % 2 = 0) := by
  have h := bitMask_parity cs x
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb with hb | hb <;> cases hd : dot x (bitMask cs) <;>
    simp [hb, hd, Bool.toNat] at h ⊢ <;> omega

/-- The original caps, PSD condition and parity already exclude normalized
denominators 2¹⁴, 2¹³ and 2¹². The two potentially removable high
baselines are eliminated by the 13-column signed Gram argument. -/
theorem candidate_raw_divisible_eight (f : Word → Int)
    (hf : f FlatRemoval.origin = 6)
    (hp : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hn : ∀ a ∈ labels, 0 ≤ walsh f a) :
    ∀ a ∈ labels, walsh f a % 8 = 0 := by
  apply high_denominators_excluded f hp hn
  constructor
  · intro hd
    have H := no_sparse_baseline f (FlatRemoval.spike FlatRemoval.origin 2)
      FlatRemoval.origin hf (by simp [FlatRemoval.spike]) hp hcap
      (fun a _ => by by_cases h : a = FlatRemoval.origin <;> simp [FlatRemoval.spike,h])
      (fun a ha _ => by simp [FlatRemoval.spike,ha])
    apply H
    intro a ha
    change walsh (fun y => if y = FlatRemoval.origin then 2 else 0) a ≤ _
    rw [walsh_spike _ FlatRemoval.origin_mem, FlatRemoval.chi_origin, Int.mul_one]
    exact hd a ha
  · intro b cs hcs hlin hcover
    let t := bitMask cs
    let s := decide (b % 2 = 0)
    have ht : t ∈ labels := by
      have h : t.length = 14 := by simp [t,bitMask,hcs]
      rw [labels, ← h]
      exact mem_words_of_length _
    have hto : t ≠ FlatRemoval.origin := by
      obtain ⟨a, ha, hao⟩ := hlin
      have httrue : true ∈ t := List.mem_map.mpr ⟨a,ha,by simp [hao]⟩
      intro he
      rw [he] at httrue
      have hh : ¬ true ∈ FlatRemoval.origin := by decide
      exact hh httrue
    have H := no_sparse_baseline f (FlatRemoval.hyperBaseline t s) t hf
      (by simp [FlatRemoval.hyperBaseline, FlatRemoval.spike, Ne.symm hto]) hp hcap
      (fun a _ => by
        by_cases ha : a = FlatRemoval.origin <;> by_cases hb : a = t <;>
          cases hsgn : s <;>
          simp only [FlatRemoval.hyperBaseline,FlatRemoval.spike,ha,hb,hto,Ne.symm hto,
            ite_true,ite_false,sgn] <;> decide)
      (fun a ha hb => by simp [FlatRemoval.hyperBaseline,FlatRemoval.spike,ha,hb])
    apply H
    intro a ha
    rw [FlatRemoval.hyperBaseline_walsh t ht s a ha]
    by_cases he : dot a t = s
    · rw [ite_eq_left he]
      exact hcover a ha ((mask_cut b cs a).mpr he)
    · rw [ite_eq_right he]
      exact hn a ha

#print axioms no_sparse_baseline
#print axioms candidate_raw_divisible_eight

end Zaremsky.SparseBaseline
