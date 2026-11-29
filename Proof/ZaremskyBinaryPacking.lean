import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Zaremsky.BinaryPacking
open scoped BigOperators

abbrev Bit := ZMod 2
variable {P I : Type*} [AddCommGroup P] [Fintype P] [Fintype I] [DecidableEq I]

def wt (x : I → Bit) : Nat := (Finset.univ.filter (fun i => x i = 1)).card

private theorem bit_ne_one (x : Bit) : x ≠ 1 → x = 0 := by
  revert x
  decide

/-- A direct radius-one packing after puncturing the support of a
weight-six word. One retained inside bit distinguishes the two
possible preimages of a punctured word. -/
theorem card_bound_with_six (C : P →+ (I → Bit)) (hI : Fintype.card I = 15)
    (hmin : ∀ p, p ≠ 0 → 6 ≤ wt (C p))
    (a : P) (ha : wt (C a) = 6) : Fintype.card P ≤ 102 := by
  classical
  let S : Finset I := Finset.univ.filter (fun i => C a i = 1)
  let J := {i : I // i ∉ S}
  have hS : S.card = 6 := ha
  have hJ : Fintype.card J = 9 := by
    change Fintype.card {i : I // ¬i ∈ S} = 9
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hI, hS]
  have hmem (i : I) : i ∈ S ↔ C a i = 1 := by simp [S]
  have hzero (i : I) (hi : i ∉ S) : C a i = 0 :=
    bit_ne_one _ (fun h => hi ((hmem i).mpr h))
  obtain ⟨i₀, hi₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let one (t : Option J) (j : J) : Bit := if t = some j then 1 else 0
  let enc (z : P × Option J) : (J → Bit) × Bit :=
    (fun j => C z.1 j.val + one z.2 j, C z.1 i₀)
  have hinj : Function.Injective enc := by
    rintro ⟨p,u⟩ ⟨q,v⟩ h
    have hfirst (j : J) : C p j.val + one u j = C q j.val + one v j :=
      congrFun (congrArg Prod.fst h) j
    have hc : C p i₀ = C q i₀ := congrArg Prod.snd h
    let b := p-q
    have he (j : I) : C b j = C p j - C q j := by simp [b,map_sub]
    let Bad : Finset I :=
      (Finset.univ.filter (fun j : J => u = some j ∨ v = some j)).image Subtype.val
    have hout (j : I) (hn : j ∉ S) (hb : j ∉ Bad) : C b j = 0 := by
      have H := hfirst ⟨j,hn⟩
      have hu : u ≠ some (⟨j,hn⟩ : J) := fun h => hb
        (Finset.mem_image.mpr ⟨⟨j,hn⟩,by simp [h],rfl⟩)
      have hv : v ≠ some (⟨j,hn⟩ : J) := fun h => hb
        (Finset.mem_image.mpr ⟨⟨j,hn⟩,by simp [h],rfl⟩)
      simp only [one,hu,hv,ite_false,add_zero] at H
      exact (he j).trans (sub_eq_zero.mpr H)
    have hBad : Bad.card ≤ 2 := by
      apply Finset.card_image_le.trans
      have hsplit :
          (Finset.univ.filter (fun j : J => u = some j ∨ v = some j)) =
            (Finset.univ.filter (fun j : J => u = some j)) ∪
            (Finset.univ.filter (fun j : J => v = some j)) := by ext; simp
      rw [hsplit]
      have hh (t : Option J) : (Finset.univ.filter (fun j : J => t = some j)).card ≤ 1 := by
        cases t with
        | none => simp
        | some k =>
          have hE : (Finset.univ.filter (fun j : J => some k = some j)) = {k} := by
            ext j; simp [eq_comm]
          rw [hE, Finset.card_singleton]
      exact (Finset.card_union_le _ _).trans (by have := hh u; have := hh v; omega)
    have hno : C b i₀ = 0 := (he i₀).trans (sub_eq_zero.mpr hc)
    have hB : b = 0 := by
      by_cases hbn : b = 0
      · exact hbn
      exfalso
      by_cases hba : b+a=0
      · have heq := congrArg (fun z : P => C z i₀) hba
        simp [map_add,hno,(hmem i₀).mp hi₀] at heq
      · have hz (j : I) :
          (if C b j = 1 then 1 else 0) + (if C (b+a) j = 1 then 1 else 0) ≤
            (if j ∈ S then 1 else 0) + 2 * (if j ∈ Bad then 1 else 0) := by
          by_cases h : j ∈ S
          · have hχ : C (b+a) j = C b j + 1 := by simp [map_add,(hmem j).mp h]
            have cases_bit : ∀ x : Bit, x = 0 ∨ x = 1 := by decide
            rcases cases_bit (C b j) with f | f <;>
              simp [hχ,h,f,show (1:Bit)+1=0 by decide]
          · by_cases hd : j ∈ Bad
            · simp only [h,hd,ite_false,ite_true]
              split <;> split <;> decide
            · simp [h,hd,hout j h hd,map_add,hzero j h]
        have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun j _ => hz j)
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter] at hh
        have hs : Finset.univ.filter (fun j => j ∈ S) = S := by ext; simp
        have hs' : Finset.univ.filter (fun j => j ∈ Bad) = Bad := by ext; simp
        rw [hs,hs',hS] at hh
        change wt (C b) + wt (C (b+a)) ≤ 6 + 2 * Bad.card at hh
        have h1 := hmin b hbn
        have h2 := hmin (b+a) hba
        omega
    have hpq : p=q := sub_eq_zero.mp hB
    subst q
    have hh (j : J) : one u j = one v j := add_left_cancel (hfirst j)
    have huv : u=v := by
      cases u with
      | none =>
        cases v with
        | none => rfl
        | some j => have hz := hh j; simp [one] at hz
      | some i =>
        have hz := hh i
        by_cases h : v = some i
        · exact h.symm
        · simp [one,h] at hz
    rw [huv]
  have hc := Fintype.card_le_of_injective enc hinj
  have hh : Fintype.card (J → Bit) = 512 := by
    simp [Fintype.card_pi,ZMod.card, hJ]
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_option, hh, hJ, ZMod.card] at hc
  omega

omit [DecidableEq I] in
/-- Without a word of weight six, averaging bounds the code by sixteen. -/
theorem card_bound_without_six (C : P →+ (I → Bit)) (hI : Fintype.card I = 15)
    (hmin : ∀ p, p ≠ 0 → 6 ≤ wt (C p)) (heven : ∀ p, 2 ∣ wt (C p))
    (h : ¬ ∃ a, wt (C a) = 6) : Fintype.card P ≤ 16 := by
  classical
  have hw (p : P) (hp : p ≠ 0) : 8 ≤ wt (C p) := by
    have hh := hmin p hp
    have he := heven p
    have hn : wt (C p) ≠ 6 := fun he => h ⟨p,he⟩
    omega
  have havg (i : I) : 2 * (∑ p : P, if C p i = 1 then 1 else 0) ≤ Fintype.card P := by
    by_cases h : ∃ q : P, C q i = 1
    · obtain ⟨q,hq⟩ := h
      let a (p : P) : Nat := if C p i = 1 then 1 else 0
      have he : (∑ p, a (p+q)) = ∑ p, a p :=
        Fintype.sum_equiv (Equiv.addRight q) (fun p => a (p+q)) a (fun _ => rfl)
      have hpoint (p : P) : a p + a (p+q) = 1 := by
        unfold a
        have hb : ∀ x : Bit, x=0 ∨ x=1 := by decide
        have hh : C (p+q) i = C p i + 1 := by simp [map_add,hq]
        rcases hb (C p i) with hs | hs <;> simp [hh,hs,show (1:Bit)+1=0 by decide]
      have hsum : (∑ p, (a p + a (p+q))) = Fintype.card P := by simp [hpoint]
      rw [Finset.sum_add_distrib,he] at hsum
      change 2 * (∑ p, a p) ≤ Fintype.card P
      omega
    · have hnone (p : P) : C p i ≠ 1 := fun hh => h ⟨p,hh⟩
      simp [hnone]
  have htotal : 2*(∑ p : P, wt (C p)) ≤ 15 * Fintype.card P := by
    simp only [wt, Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    have hh := Finset.sum_le_sum (s := (Finset.univ : Finset I)) (fun i _ => havg i)
    simpa only [Finset.mul_sum, Finset.sum_const, Finset.card_univ,hI,nsmul_eq_mul,Nat.cast_id] using hh
  have hbelow : 8 * (Fintype.card P - 1) ≤ ∑ p : P, wt (C p) := by
    have hh := Finset.sum_le_sum (s := (Finset.univ.erase (0:P)))
      (fun p hp => hw p (Finset.ne_of_mem_erase hp))
    have ht := Finset.sum_le_sum_of_subset (f := fun p => wt (C p)) (Finset.erase_subset (0:P) Finset.univ)
    exact (by simpa [Finset.card_erase_of_mem, mul_comm] using hh : 8 * (Fintype.card P - 1) ≤ _).trans ht
  omega

/-- A binary linear code of length fifteen, even weights, and
minimum weight six has fewer than 128 codewords. -/
theorem card_bound (C : P →+ (I → Bit)) (hI : Fintype.card I = 15)
    (hmin : ∀ p, p ≠ 0 → 6 ≤ wt (C p)) (heven : ∀ p, 2 ∣ wt (C p)) :
    Fintype.card P ≤ 102 := by
  classical
  by_cases h : ∃ a, wt (C a) = 6
  · obtain ⟨a,ha⟩ := h
    exact card_bound_with_six C hI hmin a ha
  exact (card_bound_without_six C hI hmin heven h).trans (by decide)

#print axioms card_bound_with_six
#print axioms card_bound

end Zaremsky.BinaryPacking
