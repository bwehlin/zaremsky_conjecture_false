import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Zaremsky.Contraction

open scoped BigOperators

abbrev T := ZMod 3

variable {I R G : Type*} [Fintype I] [Fintype R] [AddCommGroup G] [DecidableEq G]

/-- Coefficient sum in one spectral type. -/
noncomputable def typeSum (v : I → G) (t l : I → T) (u : G) : T :=
  ∑ k, if v k = u then t k * l k else 0

omit [Fintype I] [DecidableEq G] in
private theorem target_left (v : I → G) (i j : I) :
    v i = v i + v j ↔ v j = 0 := by
  constructor
  · intro h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  · intro h
    rw [h, add_zero]

omit [Fintype I] [DecidableEq G] in
private theorem target_right (v : I → G) (i j : I) :
    v j = v i + v j ↔ v i = 0 := by
  rw [add_comm (v i) (v j), target_left]

/-- In `ZMod 3`, division by four has no effect. The corrections in
the first moments supply precisely the two repeated indices missing
from the distinct-index triple-moment formula. -/
theorem contract (v : I → G) (t l : I → T) (Y : R → I → T)
    (ht : ∀ i, t i * t i = 1)
    (hs : ∀ r i, Y r i * Y r i = 1)
    (hfirst : ∀ i, (∑ r, Y r i) = 1 + (if v i = 0 then t i else 0))
    (hthird : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (∑ r, Y r i * Y r j * Y r k) =
      if v k = v i + v j then t i * t j * t k else 0)
    (hker : ∀ r, (∑ k, Y r k * l k) = 0)
    (i j : I) (hij : i ≠ j) :
    l i + l j + t i * t j * typeSum v t l (v i + v j) = 0 := by
  classical
  have hrow (k : I) :
      (∑ r, Y r i * Y r j * Y r k) =
        (if k = i then 1 else 0) + (if k = j then 1 else 0) +
        (if v k = v i + v j then t i * t j * t k else 0) := by
    by_cases hki : k = i
    · subst k
      have hh (r : R) : Y r i * Y r j * Y r i = Y r j := by
        calc
          _ = (Y r i * Y r i) * Y r j := by ring
          _ = _ := by rw [hs, one_mul]
      simp only [hh, hfirst, if_pos rfl, hij, if_false, add_zero, target_left]
      have ht' : t i * t j * t i = t j := by
        rw [mul_comm (t i) (t j), mul_assoc, ht, mul_one]
      simp [ht']
    · by_cases hkj : k = j
      · subst k
        have hh (r : R) : Y r i * Y r j * Y r j = Y r i := by
          rw [mul_assoc, hs, mul_one]
        simp only [hh, hfirst, Ne.symm hij, if_false, if_pos rfl, zero_add, target_right]
        simp [mul_assoc, ht]
      · rw [hthird i j k hij (Ne.symm hki) (Ne.symm hkj)]
        simp [hki, hkj]
  have he : (∑ k, (∑ r, Y r i * Y r j * Y r k) * l k) = 0 := by
    simp_rw [Finset.sum_mul, Finset.sum_comm (s := (Finset.univ : Finset I)),
      mul_assoc, ← Finset.mul_sum, hker, mul_zero, Finset.sum_const_zero]
  simp only [hrow, add_mul, Finset.sum_add_distrib] at he
  have hdel (a : I) : (∑ k, (if k = a then 1 else 0) * l k) = l a := by
    simp_rw [ite_mul, one_mul, zero_mul]
    simp
  have htyp : (∑ k, (if v k = v i + v j then t i * t j * t k else 0) * l k) =
      t i * t j * typeSum v t l (v i + v j) := by
    rw [typeSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : v k = v i + v j <;> simp [h, mul_assoc]
  rwa [hdel, hdel, htyp] at he

/-- Local equation for a pair of distinct coordinate slots. -/
def PairEquations (v : I → G) (t l : I → T) : Prop :=
  ∀ i j, i ≠ j → l i + l j + t i * t j * typeSum v t l (v i + v j) = 0

omit [AddCommGroup G] in
theorem absent_typeSum (v : I → G) (t l : I → T) (u : G)
    (h : ∀ k, v k ≠ u) : typeSum v t l u = 0 := by
  simp [typeSum, h]

omit [AddCommGroup G] in
theorem singleton_typeSum [DecidableEq I] (v : I → G) (t l : I → T) (i : I)
    (h : ∀ k, v k = v i → k = i) : typeSum v t l (v i) = t i * l i := by
  unfold typeSum
  have hiff (k : I) : v k = v i ↔ k = i :=
    ⟨h k, fun hk => congrArg v hk⟩
  simp [hiff]

theorem missing_sum (v : I → G) (t l : I → T) (h : PairEquations v t l)
    (i j : I) (hij : i ≠ j) (hmiss : ∀ k, v k ≠ v i + v j) :
    l i + l j = 0 := by
  simpa [absent_typeSum v t l _ hmiss] using h i j hij

theorem same_phase (v : I → G) (t l : I → T) (h : PairEquations v t l)
    (i i' j : I) (hij : i ≠ j) (hij' : i' ≠ j)
    (hv : v i' = v i) (ht : t i' = t i) : l i = l i' := by
  have h1 := h i j hij
  have h2 := h i' j hij'
  rw [hv, ht] at h2
  linear_combination h1 - h2

theorem opposite_phase (v : I → G) (t l : I → T) (h : PairEquations v t l)
    (i i' j : I) (hij : i ≠ j) (hij' : i' ≠ j)
    (hv : v i' = v i) (ht : t i' = -t i) :
    l i + l i' + 2 * l j = 0 := by
  have h1 := h i j hij
  have h2 := h i' j hij'
  rw [hv, ht] at h2
  linear_combination h1 + h2

private theorem twice_injective (x y : T) (h : 2 * x = 2 * y) : x = y := by
  have h' := congrArg (fun z : T => 2 * z) h
  have hh : (2 : T) * 2 = 1 := by decide
  simpa only [← mul_assoc, hh, one_mul] using h'

/-- A missing-sum edge away from a pair of opposite twins kills
every slot other than the two twins. -/
theorem opposite_phase_kills_others (v : I → G) (t l : I → T)
    (h : PairEquations v t l) (i i' p q : I)
    (hp : i ≠ p) (hp' : i' ≠ p) (hq : i ≠ q) (hq' : i' ≠ q)
    (hpq : p ≠ q) (hv : v i' = v i) (ht : t i' = -t i)
    (hmiss : ∀ k, v k ≠ v p + v q) :
    ∀ j, i ≠ j → i' ≠ j → l j = 0 := by
  have hsame (j : I) (hj : i ≠ j) (hj' : i' ≠ j) : l j = l p := by
    apply twice_injective
    have h1 := opposite_phase v t l h i i' j hj hj' hv ht
    have h2 := opposite_phase v t l h i i' p hp hp' hv ht
    linear_combination h1 - h2
  have hz := missing_sum v t l h p q hpq hmiss
  rw [hsame q hq hq'] at hz
  have hzero : l p = 0 := by
    apply twice_injective
    linear_combination hz
  intro j hj hj'
  exact (hsame j hj hj').trans hzero

/-- With an all-zero other-slot conclusion, a cross-type equation
kills both twins if its target is not their type. -/
theorem opposite_twins_killed (v : I → G) (t l : I → T)
    (h : PairEquations v t l) (i i' j : I) (hij : i ≠ j) (hij' : i' ≠ j)
    (hv : v i' = v i) (hnz : v j ≠ 0)
    (hz : ∀ k, i ≠ k → i' ≠ k → l k = 0) :
    l i = 0 ∧ l i' = 0 := by
  have htarget : v i ≠ v i + v j := fun hh => hnz ((target_left v i j).mp hh)
  have hsum : typeSum v t l (v i + v j) = 0 := by
    unfold typeSum
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · simp [hki, htarget]
    · by_cases hki' : k = i'
      · simp [hki', hv, htarget]
      · simp [hz k (Ne.symm hki) (Ne.symm hki')]
  constructor
  · simpa [hz j hij hij', hsum] using h i j hij
  · simpa [hv, hz j hij hij', hsum] using h i' j hij'

/-- A zero slot has zero coefficient as soon as a missing-sum edge
joins two simple, nonzero sites. -/
theorem zero_slot (v : I → G) (t l : I → T)
    (h : PairEquations v t l) (ht : ∀ i, t i * t i = 1)
    (z p q : I) (hz : v z = 0) (hp : v p ≠ 0) (hq : v q ≠ 0)
    (hpq : p ≠ q) (hmiss : ∀ k, v k ≠ v p + v q)
    (hpuniq : ∀ k, v k = v p → k = p)
    (hquniq : ∀ k, v k = v q → k = q) : l z = 0 := by
  classical
  have hpz : p ≠ z := fun he => hp (by simpa [he] using hz)
  have hqz : q ≠ z := fun he => hq (by simpa [he] using hz)
  have h1 := h p z hpz
  have h2 := h q z hqz
  rw [hz, add_zero, singleton_typeSum v t l p hpuniq] at h1
  rw [hz, add_zero, singleton_typeSum v t l q hquniq] at h2
  have hs := missing_sum v t l h p q hpq hmiss
  apply twice_injective
  linear_combination h1 + h2 - (1 + t z) * hs -
    t z * l p * ht p - t z * l q * ht q

/-- At a repeated type with equal phases and a third slot,
the common coefficient is the zero-type sum. -/
theorem same_phase_repeated_value (v : I → G) (t l : I → T) (h : PairEquations v t l)
    (i i' j : I) (hii : i ≠ i') (hij : i ≠ j) (hij' : i' ≠ j)
    (hv : v i' = v i) (ht : t i' = t i) (hsq : t i * t i = 1)
    (h2 : v i + v i = 0) : l i = typeSum v t l 0 := by
  have hsame := same_phase v t l h i i' j hij hij' hv ht
  have he := h i i' hii
  rw [hv, ht, hsq, h2, one_mul, ← hsame] at he
  have hh : (2 : T) + 1 = 0 := by decide
  have hc : l i + l i + l i = 0 := by
    calc
      _ = (2 + 1) * l i := by ring
      _ = _ := by simp [hh]
  linear_combination hc - he

#print axioms contract
#print axioms opposite_phase_kills_others
#print axioms opposite_twins_killed
#print axioms zero_slot
#print axioms same_phase_repeated_value

end Zaremsky.Contraction
