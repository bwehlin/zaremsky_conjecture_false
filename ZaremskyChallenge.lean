import ZaremskyHomology

/-- Zaremsky's conjecture fails: the radius 18462 is at least the dimension
15943, but the closed Vietoris–Rips complex of (ℤ^15943, ℓ¹) at radius 18462
has nonzero reduced mod-2 homology (some cycle is not a boundary). The cycle has at least two vertices
per simplex (n counts vertices, so its degree n - 1 is at least 1): this is not H_0. -/
theorem Zaremsky.VRComplex_nonzero_reduced_homology :
    ∃ n, 2 ≤ n ∧ ∃ x : Zaremsky.VRChain 15943 18462 n, Zaremsky.IsCycle x ∧ ¬ Zaremsky.IsBoundary x := by
  sorry

/-- Binary padding: for every radius `18462 ≤ r ≤ d + 2519` (so `d ≥ 15943`), the
closed Vietoris–Rips complex of (ℤ^d, ℓ¹) at radius r has nonzero reduced mod-2
homology. The cycle has at least two vertices
per simplex (n counts vertices, so its degree n - 1 is at least 1): this is not H_0. -/
theorem Zaremsky.VRComplex_nonzero_reduced_homology_padded {d r : ℕ}
    (hr : 18462 ≤ r) (hrd : r ≤ d + 2519) :
    ∃ n, 2 ≤ n ∧ ∃ x : Zaremsky.VRChain d r n, Zaremsky.IsCycle x ∧ ¬ Zaremsky.IsBoundary x := by
  sorry

/-- Radius equal to dimension: for every d ≥ 18462 the closed Vietoris–Rips
complex of (ℤ^d, ℓ¹) at radius d has nonzero reduced mod-2 homology. The cycle has at least two vertices
per simplex (n counts vertices, so its degree n - 1 is at least 1): this is not H_0. -/
theorem Zaremsky.VRComplex_nonzero_reduced_homology_diagonal {d : ℕ} (hd : 18462 ≤ d) :
    ∃ n, 2 ≤ n ∧ ∃ x : Zaremsky.VRChain d d n, Zaremsky.IsCycle x ∧ ¬ Zaremsky.IsBoundary x := by
  sorry
