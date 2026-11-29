import ZaremskyAffineRecovery
import ZaremskySparseBaseline
import ZaremskyBinaryPacking

namespace Zaremsky.RecoveryCandidate
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.SparseBaseline Zaremsky.ResidualSamples
open Zaremsky.AffineBaseline

abbrev Index := Option Coord

def omits : Index → Finset Coord
  | none => ∅
  | some i => {i}

def generator (i : Index) : Word := om (omits i)

theorem generator_mem (i : Index) : generator i ∈ labels := om_mem _

private theorem mem_omit (a : Coord) (i : Index) : a ∈ omits i ↔ some a = i := by
  cases i <;> simp [omits]

theorem w_generator (i : Index) : w (generator i) = -1 := by
  cases i <;> simp [generator, omits, w, fullWeight, bits_om]

private theorem triple_generator (i j k : Index) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    triple generator i j k = om (omits i ∪ omits j ∪ omits k) := by
  simp only [triple,generator,om,xor_ofFn]
  apply congrArg List.ofFn
  funext a
  simp only [Finset.mem_union,mem_omit]
  by_cases hi : some a = i
  · have hj := fun h : some a = j => hij (hi.symm.trans h)
    have hk := fun h : some a = k => hik (hi.symm.trans h)
    simp [hi,hj,hk,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
  · by_cases hj : some a = j
    · have hk := fun h : some a = k => hjk (hj.symm.trans h)
      simp [hi,hj,hk,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]
    · by_cases hk : some a = k <;> simp [hi,hj,hk,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]

private theorem one_union (a : Coord) (S : Finset Coord) : ({a} ∪ S) = insert a S := by
  ext x; simp

private theorem omissions_count (i j k : Index) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    (omits i ∪ omits j ∪ omits k).card = 2 ∨ (omits i ∪ omits j ∪ omits k).card = 3 := by
  cases i <;> cases j <;> cases k <;>
    simp_all [omits, one_union, Finset.union_assoc, Finset.card_insert_of_notMem]

theorem w_triple (i j k : Index) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    w (triple generator i j k) = 0 := by
  rw [triple_generator i j k hij hik hjk]
  have h := omissions_count i j k hij hik hjk
  unfold w fullWeight
  rw [bits_om]
  rcases h with h | h <;> rw [h] <;> decide

/-- This version uses the original caps and original parity, without
assuming any first- or third-moment facts about the competitor. -/
theorem capped_candidate_four_to_six {P : Type*} [AddCommGroup P]
    [DecidableEq (P →+ Bit)] (A : IndexedFlat P)
    (f : Word → Int)
    (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a)
    (i : Index) (hi : probe A (generator i) ≠ 0) :
    let v : {j : Index // j ≠ i} → (P →+ Bit) := fun j => probe A (generator j.val)
    let d := probe A (generator i)
    4 ≤ (TypeRecovery.reps v d).card ∧ (TypeRecovery.reps v d).card ≤ 6 := by
  let s := f (generator i)
  have hfirst : s = 1 ∨ s = -1 := by
    have hp := hpar _ (generator_mem i)
    have hc := hcap _ (generator_mem i)
    rw [w_generator] at hp hc
    change f (generator i) = 1 ∨ f (generator i) = -1
    have hn : max (-1:Int) (-(-1)) = 1 := by decide
    rw [hn] at hc
    omega
  have hs : s*s = 1 := by rcases hfirst with h | h <;> rw [h] <;> decide
  have hthird (i j k : Index) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      f (triple generator i j k) = 0 := by
    have hm : triple generator i j k ∈ labels :=
      xor_mem _ _ (xor_mem _ _ (generator_mem i) (generator_mem j)) (generator_mem k)
    have hc := hcap _ hm
    rw [w_triple i j k hij hik hjk] at hc
    exact le_antisymm (by simpa using hc.2) (by simpa using hc.1)
  have hc : Fintype.card Index = 15 := by simp [Index,Coord]
  exact AffineRecovery.affine_four_to_six A f hf hpar hdom generator generator_mem
    hc s hs hthird i hs hi

private theorem dot_ofFn {n : Nat} (f g : Fin n → Bool) :
    toBit (dot (List.ofFn f) (List.ofFn g)) = ∑ a, toBit (f a) * toBit (g a) := by
  have hx : ∀ a b, toBit (xor a b) = toBit a + toBit b := by decide
  have ha : ∀ a b, toBit (a && b) = toBit a * toBit b := by decide
  induction n with
  | zero => simp [List.ofFn_zero,dot,toBit]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dot, hx, ha, ih, Fin.sum_univ_succ]

/-- Each binary coordinate is present in exactly fourteen generators.
Consequently the sum of all fifteen restricted character labels is zero. -/
theorem generator_probe_sum {P : Type*} [AddCommGroup P] (A : IndexedFlat P) :
    (∑ i : Index, probe A (generator i)) = 0 := by
  classical
  ext p
  rw [AddMonoidHom.zero_apply]
  have hv := mem_words_length (A.shift p).property
  let g (a : Coord) : Bool := (A.shift p).val[a.val]'(by rw [hv]; exact a.isLt)
  have hg : (A.shift p).val = List.ofFn g := by
    apply List.ext_getElem
    · simp [hv]
    · intro i hi hj
      rw [List.getElem_ofFn]
  have hsum : (∑ i : Index, probe A (generator i)) p =
      ∑ i : Index, toBit (dot (generator i) (A.shift p).val) := by
    let ev : (P →+ Bit) →+ Bit :=
      { toFun := fun h => h p, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum ev (fun i => probe A (generator i)) Finset.univ
  rw [hsum, hg]
  simp only [generator,om,dot_ofFn]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [← Finset.sum_mul]
  suffices hz : (∑ x : Index, toBit (decide (a ∉ omits x))) = 0 by rw [hz,zero_mul]
  have hh (i : Index) : toBit (decide (a ∉ omits i)) = if i ≠ some a then 1 else 0 := by
    by_cases he : i = some a
    · simp [he,mem_omit,toBit]
    · simp [he, Ne.symm he, mem_omit,toBit]
  rw [show (∑ i : Index, toBit (decide (a ∉ omits i))) =
      ∑ i : Index, if i ≠ some a then 1 else 0 from Finset.sum_congr rfl (fun i _ => hh i)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (Finset.univ.filter (fun i : Index => i ≠ some a)).card = 14 := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    simp [Index,Coord]
  rw [hc]
  decide

/-- Every nonzero probe word of a dominated flat has weight at least six.
The hypothesis supplies one nonzero entry; the zero word is unrestricted. -/
theorem capped_candidate_probe_weight {P : Type*} [AddCommGroup P]
    [DecidableEq (P →+ Bit)] (A : IndexedFlat P) (f : Word → Int)
    (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a)
    (p : P) (i : Index) (hi : probe A (generator i) p = 1) :
    6 ≤ (Finset.univ.filter (fun j : Index => probe A (generator j) p = 1)).card := by
  let e : (P →+ Bit) →+ Bit :=
    { toFun := fun h => h p
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let v := fun j : Index => probe A (generator j)
  have hd : v i + v i = 0 := by
    have h : ∀ z : Bit, z + z = 0 := by decide
    ext x
    exact h _
  have hv : v i ≠ 0 := fun h => by
    have he : v i p = 0 := congrArg (fun k : P →+ Bit => k p) h
    have hf : (0 : Bit) ≠ 1 := by decide
    exact hf (he.symm.trans hi)
  exact TypeRecovery.probe_weight_six v e i hi hd (generator_probe_sum A)
    (capped_candidate_four_to_six A f hf hpar hcap hdom i hv).1

/-- The fifteen tests separate directions. This gives an injective
binary probe code, not just a lower bound for a word assumed nonzero. -/
theorem generator_probe_injective {P : Type*} [AddCommGroup P] (A : IndexedFlat P) :
    Function.Injective (fun p : P => fun i : Index => probe A (generator i) p) := by
  have kernel (p : P) (h : ∀ i : Index, probe A (generator i) p = 0) : p = 0 := by
    apply A.shift_injective
    apply Subtype.ext
    rw [A.shift_zero]
    have hv := mem_words_length (A.shift p).property
    let g (a : Coord) : Bool := (A.shift p).val[a.val]'(by rw [hv]; exact a.isLt)
    have hg : (A.shift p).val = List.ofFn g := by
      apply List.ext_getElem
      · simp [hv]
      · intro i hi hj
        rw [List.getElem_ofFn]
    have hsum (i : Index) : (∑ a : Coord, (if a ∈ omits i then 0 else 1) * toBit (g a)) = 0 := by
      have he := h i
      change toBit (dot (generator i) (A.shift p).val) = 0 at he
      rw [hg] at he
      simp only [generator,om,dot_ofFn] at he
      refine Eq.trans ?_ he
      apply Finset.sum_congr rfl
      intro a _
      by_cases hh : a ∈ omits i <;> simp [hh,toBit]
    have hf (a : Coord) : g a = false := by
      have h0 := hsum none
      simp [omits] at h0
      have h1 := hsum (some a)
      simp only [omits,Finset.mem_singleton,ite_mul,zero_mul,one_mul] at h1
      have h2 (x : Coord) : toBit (g x) =
          (if x = a then toBit (g a) else 0) + (if x = a then 0 else toBit (g x)) := by
        by_cases h : x = a <;> simp [h]
      have hh : (∑ x : Coord, toBit (g x)) = toBit (g a) := by
        calc
          _ = ∑ x : Coord,
              ((if x = a then toBit (g a) else 0) + (if x = a then 0 else toBit (g x))) :=
            Finset.sum_congr rfl (fun x _ => h2 x)
          _ = _ := by simp [Finset.sum_add_distrib, h1]
      have h3 : toBit (g a) = 0 := hh.symm.trans h0
      cases h : g a <;> simp [h,toBit] at *
    apply List.ext_getElem
    · simp [FlatRemoval.origin,hv]
    · intro i hi hj
      have hi' : i < 14 := by simpa [hv] using hi
      change (A.shift p).val[i] = (List.replicate 14 false)[i]
      rw [List.getElem_replicate]
      exact hf ⟨i,hi'⟩
  intro p q h
  apply sub_eq_zero.mp
  apply kernel
  intro i
  have he : probe A (generator i) p = probe A (generator i) q := congrFun h i
  rw [map_sub, he, sub_self]

/-- A dominated mass-two affine flat has a direction group of order
less than 128; in particular its binary affine dimension is at most six. -/
theorem dominated_flat_small {P : Type*} [AddCommGroup P] [Fintype P]
    [DecidableEq (P →+ Bit)] (A : IndexedFlat P) (f : Word → Int)
    (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a) :
    Fintype.card P ≤ 102 := by
  classical
  let C : P →+ (Index → Bit) :=
    { toFun := fun p i => probe A (generator i) p
      map_zero' := funext (fun i => map_zero (probe A (generator i)))
      map_add' := fun p q => funext (fun i => map_add (probe A (generator i)) p q) }
  apply BinaryPacking.card_bound C (by simp [Index,Coord])
  · intro p hp
    have hone : ∃ i : Index, C p i = 1 := by
      by_contra! ht
      apply hp
      apply generator_probe_injective A
      funext i
      have hbit : ∀ z : Bit, z ≠ 1 → z = 0 := by decide
      change C p i = C 0 i
      rw [map_zero]
      exact hbit _ (ht i)
    obtain ⟨i,hi⟩ := hone
    exact capped_candidate_probe_weight A f hf hpar hcap hdom p i hi
  · intro p
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    let ev : (P →+ Bit) →+ Bit :=
      { toFun := fun h => h p, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h := congrArg ev (generator_probe_sum A)
    rw [map_sum,map_zero] at h
    change (∑ i : Index, C p i) = 0 at h
    have he (i : Index) : C p i = if C p i = 1 then 1 else 0 := by
      have hb : ∀ z : Bit, z=1 ∨ z=0 := by decide
      rcases hb (C p i) with hp | hp <;> simp [hp]
    have hs : (∑ i : Index, C p i) = ∑ i : Index, if C p i = 1 then 1 else 0 :=
      Finset.sum_congr rfl (fun i _ => he i)
    rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h

/-- Any dominated flat with more than sixteen directions has a weight-six probe. -/
theorem dominated_flat_has_six {P : Type*} [AddCommGroup P] [Fintype P]
    [DecidableEq (P →+ Bit)] (A : IndexedFlat P) (f : Word → Int)
    (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a) :
    (16 < Fintype.card P) →
    ∃ p : P, (Finset.univ.filter (fun i : Index => probe A (generator i) p=1)).card=6 := by
  intro hcard
  by_contra hn
  classical
  let C : P →+ (Index → Bit) :=
    { toFun := fun p i => probe A (generator i) p
      map_zero' := funext (fun i => map_zero (probe A (generator i)))
      map_add' := fun p q => funext (fun i => map_add (probe A (generator i)) p q) }
  have hc : Fintype.card P ≤ 16 := by
    apply BinaryPacking.card_bound_without_six C (by simp [Index,Coord])
    · intro p hp
      have hone : ∃ i : Index, C p i = 1 := by
        by_contra! ht
        apply hp
        apply generator_probe_injective A
        funext i
        have hbit : ∀ z : Bit, z ≠ 1 → z = 0 := by decide
        change C p i = C 0 i
        rw [map_zero]
        exact hbit _ (ht i)
      obtain ⟨i,hi⟩ := hone
      exact capped_candidate_probe_weight A f hf hpar hcap hdom p i hi
    · intro p
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      let ev : (P →+ Bit) →+ Bit :=
        { toFun := fun h => h p, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have h := congrArg ev (generator_probe_sum A)
      rw [map_sum,map_zero] at h
      change (∑ i : Index, C p i) = 0 at h
      have he (i : Index) : C p i = if C p i = 1 then 1 else 0 := by
        have hb : ∀ z : Bit, z=1 ∨ z=0 := by decide
        rcases hb (C p i) with hp | hp <;> simp [hp]
      have hs : (∑ i : Index, C p i) = ∑ i : Index, if C p i = 1 then 1 else 0 :=
        Finset.sum_congr rfl (fun i _ => he i)
      rw [hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact h
    · exact hn
  omega

/-- In the standard binary parameterization no flat of dimension
seven or higher can be dominated by a capped candidate. -/
theorem dominated_flat_dimension_le_six {b : Nat}
    (A : IndexedFlat (Fin b → Bit)) (f : Word → Int)
    (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a) :
    b ≤ 6 := by
  classical
  have h := dominated_flat_small A f hf hpar hcap hdom
  have hpow : 2 ^ b ≤ 102 := by simpa [Fintype.card_pi_const, ZMod.card] using h
  by_contra hn
  have he : 7 ≤ b := by omega
  have hbig : (2 : Nat)^7 ≤ 2^b := Nat.pow_le_pow_right (by decide) he
  omega

#print axioms capped_candidate_four_to_six
#print axioms generator_probe_sum
#print axioms capped_candidate_probe_weight
#print axioms generator_probe_injective
#print axioms dominated_flat_small
#print axioms dominated_flat_dimension_le_six

end Zaremsky.RecoveryCandidate
