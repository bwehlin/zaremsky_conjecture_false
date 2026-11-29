import ZaremskyHomology
import ZaremskyHomologyEquiv

-- The live definitions of the complex and its mod-2 chains are in
-- ZaremskyHomology.lean beside this file.

/-- This disproves Zaremsky's conjecture: the radius 18462 is at least the
dimension 15943, but the closed Vietoris–Rips complex of (ℤ^15943, ℓ¹) at
radius 18462 has nonzero reduced mod-2 homology (some cycle is not a boundary). -/
theorem Zaremsky.VRComplex_nonzero_reduced_homology :
    ∃ n, ∃ x : Zaremsky.VRChain 15943 18462 n, Zaremsky.IsCycle x ∧ ¬ Zaremsky.IsBoundary x :=
  Zaremsky.exists_nonbounding_cycle Zaremsky.manhattanRips_15943_18462_nonacyclic

#print axioms Zaremsky.VRComplex_nonzero_reduced_homology
