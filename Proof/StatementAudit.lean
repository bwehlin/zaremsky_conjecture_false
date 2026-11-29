import Zaremsky

open scoped BigOperators
open Zaremsky Zaremsky.DirectRealization

-- Check the definitions used by the public statement.

example {d : ℕ} (x y : Fin d → ℤ) :
    l1Dist x y = ∑ i, |x i - y i| := rfl

example {d r : ℕ} (s : Finset (Fin d → ℤ)) :
    (VRComplex d r).face s ↔
      ∀ x ∈ s, ∀ y ∈ s, (∑ i, |x i - y i|) ≤ (r : ℤ) :=
  Iff.rfl

example {V : Type} : Zaremsky.Simplicial.Complex V = SimplicialComplex V := rfl

example {V : Type} (K : SimplicialComplex V) (t : Space K) :
    (∀ v, t.val.val v ∈ Set.Icc 0 1) ∧
      ∃ s : Finset V, K.face s ∧
        (∀ v, v ∈ s ↔ 0 < t.val.val v) ∧ (∑ v ∈ s, t.val.val v) = 1 :=
  ⟨t.val.bounded, t.property⟩

example {V : Type} (U : Set (FiniteCube V)) :
    IsOpen U ↔ ∀ A : Finset V, IsOpen (cubeInclusion A ⁻¹' U) := by
  change @IsOpen _ (⨆ A : Finset V,
    TopologicalSpace.coinduced (cubeInclusion A) inferInstance) U ↔ _
  simp only [isOpen_iSup_iff, isOpen_coinduced]

example {V : Type} (K : SimplicialComplex V) :
    (inferInstance : TopologicalSpace (Space K)) =
      TopologicalSpace.induced Subtype.val
        (inferInstance : TopologicalSpace (FiniteCube V)) := rfl

-- Each finite cube really is a product of closed unit intervals.
#check cubeCoordinates

-- The bridge to the proof's realization preserves the vertex weights.
#check homeomorph
#check homeomorph_val

#print Zaremsky.SimplicialComplex
#print Zaremsky.DirectRealization.Cube
#print Zaremsky.DirectRealization.FiniteCube
#print Zaremsky.DirectRealization.cubeInclusion
#print Zaremsky.DirectRealization.instTopologicalSpaceFiniteCube
#print Zaremsky.DirectRealization.Space
#print ContractibleSpace
#print Zaremsky.VRComplex_counterexample
#print axioms Zaremsky.VRComplex_counterexample
