import Zaremsky

open scoped BigOperators
open Zaremsky

-- Check the definitions used by the public statement.

example {d : ℕ} (x y : Fin d → ℤ) :
    l1Dist x y = ∑ i, |x i - y i| := rfl

example {d r : ℕ} (s : Finset (Fin d → ℤ)) :
    IsVRSimplex d r s ↔
      ∀ x ∈ s, ∀ y ∈ s, (∑ i, |x i - y i|) ≤ (r : ℤ) :=
  Iff.rfl

-- Simplices are graded by vertex count; the empty simplex is the unique
-- 0-vertex simplex (the augmentation), so the homology below is reduced.
example {d r : ℕ} (s : VRSimplex d r 0) : s.val = ∅ :=
  Finset.card_eq_zero.mp s.property.2

example {d r n : ℕ} (s : VRSimplex d r n) : IsVRSimplex d r s.val ∧ s.val.card = n :=
  s.property

-- Chains are finitely supported mod-2 combinations of simplices.
example {d r n : ℕ} : VRChain d r n = (VRSimplex d r n →₀ ZMod 2) := rfl

-- The boundary coefficient at b sums the coefficients of the simplices containing b.
example {d r n : ℕ} (y : VRChain d r (n + 1)) (b : VRSimplex d r n) :
    boundaryCoeff y b = ∑ a ∈ y.support, if b.val ⊆ a.val then y a else 0 := rfl

example {d r : ℕ} (x : VRChain d r 0) : IsCycle x := trivial

example {d r n : ℕ} (x : VRChain d r (n + 1)) :
    IsCycle x ↔ ∀ b, boundaryCoeff x b = 0 := Iff.rfl

example {d r n : ℕ} (x : VRChain d r n) :
    IsBoundary x ↔ ∃ y : VRChain d r (n + 1), ∀ b, x b = boundaryCoeff y b := Iff.rfl

#print Zaremsky.l1Dist
#print Zaremsky.IsVRSimplex
#print Zaremsky.VRSimplex
#print Zaremsky.VRChain
#print Zaremsky.boundaryCoeff
#print Zaremsky.IsCycle
#print Zaremsky.IsBoundary
#print Zaremsky.VRComplex_nonzero_reduced_homology
#print axioms Zaremsky.VRComplex_nonzero_reduced_homology

-- A nonbounding cycle at radius r >= 1 has at least two vertices per simplex,
-- so it lives in reduced degree >= 1, not in H_0 (proved, not assumed).
#check @Zaremsky.LowDegree.two_le_of_nonbounding
#print axioms Zaremsky.LowDegree.two_le_of_nonbounding
