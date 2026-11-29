import ZaremskyEighthMiddleExclusion

namespace Zaremsky.EighthCoveredScalars
open scoped BigOperators

/-- Integral factorial moments of the uncovered negative counts exclude
four through eight uncovered positions, with no enumeration of sample rows. -/
theorem gap {R : Type*} [Fintype R] (p : Int) (K : R → Int)
    (hp : 4 ≤ p ∧ p ≤ 8) (hn : ∀ r, 0 ≤ K r)
    (hs : (∑ r, K r) = 2*p*(p-1))
    (hpair : (∑ r, K r*(K r-1)) ≤ (p-4)*(∑ r,K r))
    (htriple : 2*(∑ r, K r*(K r-1)^2) -
      (3*p-4)*(∑ r, K r*(K r-1)) + p*(p-2)*(∑ r,K r) = 0) :
    False := by
  classical
  let A := ∑ r,K r
  let L := ∑ r,K r*(K r-1)
  let Q := ∑ r,K r*(K r-1)^2
  let S := ∑ r,K r*(K r-1-(p-4))^2
  have hS : S = Q-2*(p-4)*L + (p-4)^2*A := by
    dsimp [S,Q,L,A]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hnon : 0 ≤ S := Finset.sum_nonneg (fun r _ => mul_nonneg (hn r) (sq_nonneg _))
  change A = 2*p*(p-1) at hs
  change L ≤ (p-4)*A at hpair
  change 2*Q-(3*p-4)*L+p*(p-2)*A=0 at htriple
  have hi : 0 ≤ (12-p)*((p-4)*A-L) :=
    mul_nonneg (by omega) (sub_nonneg.mpr hpair)
  have hkey : 2*S + (12-p)*((p-4)*A-L) = 2*(p-8)*A := by
    rw [hS]
    linear_combination htriple
  have hpos : 0 < A := by
    rw [hs]
    exact mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hp8 : p=8 := by
    by_contra he
    have hz := mul_neg_of_neg_of_pos (show 2*(p-8)<0 by omega) hpos
    omega
  have hs0 : S=0 := by
    have hz : 2*(p-8)*A=0 := by rw [hp8]; ring
    rw [hz] at hkey
    omega
  have hrow (r : R) : K r=0 ∨ K r=5 := by
    have hz : K r*(K r-1-(p-4))^2=0 := by
      have h := Finset.single_le_sum (fun s _ => mul_nonneg (hn s) (sq_nonneg (K s-1-(p-4)))) (Finset.mem_univ r)
      change _ ≤ S at h
      rw [hs0] at h
      exact le_antisymm h (mul_nonneg (hn r) (sq_nonneg _))
    rw [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), hp8] at hz
    omega
  have hmul : A = 5*(∑ r : R, if K r=0 then (0:Int) else 1) := by
    dsimp [A]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun r _ => by rcases hrow r with h|h <;> simp [h])
  rw [hp8] at hs
  omega

#print axioms gap
end Zaremsky.EighthCoveredScalars
