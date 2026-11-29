import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.ZMod.Defs

open scoped BigOperators

namespace Zaremsky

/-- The ℓ¹ distance on ℤᵈ. A lattice point is a tuple of d integers. -/
def l1Dist {d : ℕ} (x y : Fin d → ℤ) : ℤ :=
  ∑ i, |x i - y i|

/-- The simplices of the closed Vietoris–Rips complex of (ℤᵈ, ℓ¹) at radius r:
finite sets of lattice points whose pairwise distances are at most r. -/
def IsVRSimplex (d r : ℕ) (s : Finset (Fin d → ℤ)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, l1Dist x y ≤ (r : ℤ)

/-- The simplices of the Vietoris–Rips complex with exactly `n` vertices.
Simplices are graded by vertex count, not dimension: the empty simplex is the
only one with `n = 0` and plays the role of the augmentation, so the homology of
these chains is reduced homology, with `n` vertices in dimension `n - 1`. -/
abbrev VRSimplex (d r n : ℕ) : Type :=
  {s : Finset (Fin d → ℤ) // IsVRSimplex d r s ∧ s.card = n}

/-- Mod-2 chains: finitely supported `ZMod 2` combinations of `n`-vertex simplices. -/
abbrev VRChain (d r n : ℕ) : Type :=
  VRSimplex d r n →₀ ZMod 2

/-- The coefficient of the boundary of `y` at the `n`-vertex simplex `b`: the sum
of the coefficients of `y` on the `(n+1)`-vertex simplices containing `b`. -/
def boundaryCoeff {d r n : ℕ} (y : VRChain d r (n + 1)) (b : VRSimplex d r n) : ZMod 2 :=
  ∑ a ∈ y.support, if b.val ⊆ a.val then y a else 0

/-- A cycle has zero boundary. Chains on the empty simplex are always cycles. -/
def IsCycle {d r : ℕ} : {n : ℕ} → VRChain d r n → Prop
  | 0, _ => True
  | _ + 1, x => ∀ b, boundaryCoeff x b = 0

/-- A boundary is the boundary of some chain with one more vertex per simplex. -/
def IsBoundary {d r n : ℕ} (x : VRChain d r n) : Prop :=
  ∃ y : VRChain d r (n + 1), ∀ b, x b = boundaryCoeff y b

end Zaremsky
