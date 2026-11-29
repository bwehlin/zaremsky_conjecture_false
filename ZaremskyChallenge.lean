import Mathlib.Data.Finset.Basic
import Mathlib.Topology.Homotopy.Contractible
import ZaremskySimplicialComplex
import ZaremskyDirectRealization

open scoped BigOperators

namespace Zaremsky
/-- The ℓ¹ distance on ℤᵈ. A lattice point is a tuple of d integers. -/
def l1Dist {d : ℕ} (x y : Fin d → ℤ) : ℤ :=
  ∑ i, |x i - y i|

/-- The closed Vietoris–Rips complex of (ℤᵈ, ℓ¹) at radius r.
A finite set is a face exactly when every pair is at distance at most r. -/
def VRComplex (d r : ℕ) : SimplicialComplex (Fin d → ℤ) where
  face s := ∀ x ∈ s, ∀ y ∈ s, l1Dist x y ≤ (r : ℤ)
  empty := by simp
  down h hs x hx y hy := h x (hs hx) y (hs hy)

end Zaremsky

/-- Zaremsky's conjecture fails: the radius 18462 is at least
the dimension 15943, but the geometric realization is not contractible. -/
theorem Zaremsky.VRComplex_counterexample :
    ¬ ContractibleSpace (Zaremsky.DirectRealization.Space (Zaremsky.VRComplex 15943 18462)) := by
  sorry
