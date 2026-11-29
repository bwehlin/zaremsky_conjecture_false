import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Zaremsky.TailScalar
open scoped BigOperators
variable {I : Type*} [DecidableEq I]

theorem choose_large (s : Finset I) (z : I → ℚ) (k : Nat) (hk : k ≤ s.card) :
    ∃ top : Finset I, top ⊆ s ∧ top.card = k ∧
      ∀ i ∈ top, ∀ j ∈ s, j ∉ top → z j ≤ z i := by
  induction k generalizing s with
  | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  | succ k ih =>
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s z hs
    obtain ⟨b,hb,hbc,hbig⟩ := ih (s.erase i) (by rw [Finset.card_erase_of_mem hi]; omega)
    have hin : i ∉ b := fun h => (Finset.mem_erase.mp (hb h)).1 rfl
    refine ⟨insert i b, Finset.insert_subset hi (hb.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hin,hbc], ?_⟩
    intro x hx j hj hjn
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hmax _ hj
    · have hji : j ≠ i := fun h => hjn (Finset.mem_insert.mpr (Or.inl h))
      exact hbig x hx' j (Finset.mem_erase.mpr ⟨hji,hj⟩)
        (fun h => hjn (Finset.mem_insert.mpr (Or.inr h)))

/-- The short affine-tail upper estimate in exact rational arithmetic. -/
theorem square_tail (top out all : Finset I) (r : I → Prop) [DecidablePred r]
    (z : I → ℚ) (a t : ℚ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/64) (ht : 0 ≤ t)
    (hz : ∀ i ∈ all, 0 ≤ z i)
    (htop : top ⊆ all) (hout : out ⊆ all)
    (hd : Disjoint top out) (hc : top.card = 11)
    (hgt : ∀ i ∈ top, t ≤ z i) (hle : ∀ i ∈ out, z i ≤ t)
    (hmass : (∑ i ∈ all, ((if r i then a else 0) + z i)) = 6)
    (hsmall : (∑ i ∈ all, z i) ≤ 2) :
    (∑ i ∈ out, ((if r i then a else 0) + z i)^2) ≤ 19/88 := by
  classical
  let M := ∑ i ∈ all, z i
  let R (i : I) : ℚ := if r i then a else 0
  have hm : 0 ≤ M := Finset.sum_nonneg hz
  have hsmall' : M ≤ 2 := hsmall
  have hr : (∑ i ∈ all, R i) = 6-M := by
    change (∑ i ∈ all, (R i + z i)) = 6 at hmass
    rw [Finset.sum_add_distrib] at hmass
    change (∑ i ∈ all, R i) + M = 6 at hmass
    linarith
  have hR (i : I) : 0 ≤ R i := by by_cases h : r i <;> simp [R,h,ha]
  have hR' (i : I) : R i ≤ a := by by_cases h : r i <;> simp [R,h,ha]
  have hR2 (i : I) : R i ^ 2 = a * R i := by by_cases h : r i <;> simp [R,h,pow_two]
  have h1 : (∑ i ∈ out, R i) ≤ 6-M := by
    rw [← hr]
    exact Finset.sum_le_sum_of_subset_of_nonneg hout (fun i _ _ => hR i)
  have h2 : (∑ i ∈ out, z i) ≤ M-11*t := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset htop hout)
      (f := z) (fun x hx _ => hz x hx)
    rw [Finset.sum_union hd] at h
    have h' := Finset.sum_le_sum (s := top) (fun i hi => hgt i hi)
    simp only [Finset.sum_const,hc,nsmul_eq_mul] at h'
    change (∑ i ∈ top, z i) + (∑ i ∈ out, z i) ≤ M at h
    norm_num at h'
    linarith
  have hpt (i : I) (hi : i ∈ out) :
      (R i + z i)^2 ≤ a * R i + (2*a+t)*z i := by
    have hpos := hz i (hout hi)
    have h := mul_nonneg (sub_nonneg.mpr (hR' i)) hpos
    have H := mul_nonneg (sub_nonneg.mpr (hle i hi)) hpos
    nlinarith [hR2 i]
  change (∑ i ∈ out, (R i + z i)^2) ≤ _
  calc
    _ ≤ ∑ i ∈ out, (a * R i + (2*a+t)*z i) := Finset.sum_le_sum hpt
    _ ≤ a*(6-M) + (2*a+t)*(M-11*t) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left h1 ha)
        (mul_le_mul_of_nonneg_left h2 (by linarith))
    _ ≤ a*(6+M) + M^2/44 := by
      have hcross := mul_nonneg ha ht
      nlinarith [sq_nonneg (22*t-M)]
    _ ≤ 19/88 := by
      have haM := mul_nonneg ha (sub_nonneg.mpr hsmall')
      have hMM := mul_nonneg (sub_nonneg.mpr hsmall') (by linarith : 0 ≤ 2+M)
      linarith only [ha', show a*(6+M) ≤ 8*a by nlinarith only [haM],
        show M^2 ≤ 4 by nlinarith only [hMM]]

theorem no_small_remainder (x : ℚ) (hu : x ≤ 19/88) (hl : 15/64 ≤ x) : False := by
  linarith

/-- Once each eleven-point set has a container with an affine-variance
tail lower bound, the odd-mask mass is strictly less than four. -/
theorem odd_mass_lt_four (all : Finset I) (hall : 11 ≤ all.card)
    (r : I → Prop) [DecidablePred r] (z : I → ℚ) (a : ℚ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/64) (hz : ∀ i ∈ all, 0 ≤ z i)
    (hmass : (∑ i ∈ all, ((if r i then a else 0) + z i)) = 6)
    (hlower : ∀ top ⊆ all, top.card = 11 →
      ∃ out ⊆ all, Disjoint top out ∧
        15/64 ≤ ∑ i ∈ out, ((if r i then a else 0) + z i)^2) :
    (∑ i ∈ all, if r i then a else 0) < 4 := by
  classical
  obtain ⟨top,htop,hcard,hsort⟩ := choose_large all z 11 hall
  obtain ⟨out,hout,hdis,hbound⟩ := hlower top htop hcard
  have hn : out.Nonempty := by
    by_contra! h
    rw [h] at hbound
    norm_num at hbound
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image out z hn
  have hsmall : ¬ (∑ i ∈ all, z i) ≤ 2 := by
    intro h
    have hu := square_tail top out all r z a (z j) ha ha' (hz j (hout hj)) hz htop hout
      hdis hcard (fun i hi => hsort i hi j (hout hj) (fun h => Finset.disjoint_left.mp hdis h hj))
      hmax hmass h
    exact no_small_remainder _ hu hbound
  rw [Finset.sum_add_distrib] at hmass
  linarith

#print axioms odd_mass_lt_four
#print axioms choose_large
#print axioms square_tail
end Zaremsky.TailScalar
