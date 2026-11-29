import Mathlib.Data.Finset.Basic
import Mathlib.Topology.Homotopy.Contractible
import ZaremskySimplicialComplex
import ZaremskyDirectRealization
import ZaremskyDirectRealizationEquiv
import ZaremskyConjectureFalse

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

-- The live definitions of the complex and its realization are in
-- ZaremskySimplicialComplex.lean and ZaremskyDirectRealization.lean beside this file.

/-- This disproves Zaremsky's conjecture: the radius 18462 is at least
the dimension 15943, but the geometric realization is not contractible. -/
theorem Zaremsky.VRComplex_counterexample :
    ¬ ContractibleSpace (Zaremsky.DirectRealization.Space (Zaremsky.VRComplex 15943 18462)) := by
  intro h
  exact Zaremsky.manhattanRips_15943_18462_not_contractible
    ((Zaremsky.DirectRealization.homeomorph _).contractibleSpace_iff.mp h)

#print axioms Zaremsky.VRComplex_counterexample
