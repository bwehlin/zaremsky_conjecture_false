import ZaremskyHomology
import ZaremskyHomologyEquiv
import ZaremskyPadding

-- The live definitions of the complex and its mod-2 chains are in
-- ZaremskyHomology.lean beside this file.

/-- This disproves Zaremsky's conjecture: the radius 18462 is at least the
dimension 15943, but the closed Vietoris–Rips complex of (ℤ^15943, ℓ¹) at
radius 18462 has nonzero reduced mod-2 homology (some cycle is not a boundary). -/
theorem Zaremsky.VRComplex_nonzero_reduced_homology :
    ∃ n, ∃ x : Zaremsky.VRChain 15943 18462 n, Zaremsky.IsCycle x ∧ ¬ Zaremsky.IsBoundary x :=
  Zaremsky.exists_nonbounding_cycle Zaremsky.manhattanRips_15943_18462_nonacyclic


/-- Binary padding: for every radius `18462 ≤ r ≤ d + 2519` (so `d ≥ 15943`), the
closed Vietoris–Rips complex of (ℤ^d, ℓ¹) at radius r has nonzero reduced mod-2
homology. -/
theorem Zaremsky.VRComplex_nonzero_reduced_homology_padded {d r : ℕ}
    (hr : 18462 ≤ r) (hrd : r ≤ d + 2519) :
    ∃ n, ∃ x : Zaremsky.VRChain d r n, Zaremsky.IsCycle x ∧ ¬ Zaremsky.IsBoundary x :=
  Zaremsky.exists_nonbounding_cycle (Zaremsky.Padding.manhattanRips_nonacyclic hr hrd)

/-- Radius equal to dimension: for every d ≥ 18462 the closed Vietoris–Rips
complex of (ℤ^d, ℓ¹) at radius d has nonzero reduced mod-2 homology. -/
theorem Zaremsky.VRComplex_nonzero_reduced_homology_diagonal {d : ℕ} (hd : 18462 ≤ d) :
    ∃ n, ∃ x : Zaremsky.VRChain d d n, Zaremsky.IsCycle x ∧ ¬ Zaremsky.IsBoundary x :=
  Zaremsky.exists_nonbounding_cycle (Zaremsky.Padding.manhattanRips_diagonal_nonacyclic hd)

#print axioms Zaremsky.VRComplex_nonzero_reduced_homology
#print axioms Zaremsky.VRComplex_nonzero_reduced_homology_padded
#print axioms Zaremsky.VRComplex_nonzero_reduced_homology_diagonal
