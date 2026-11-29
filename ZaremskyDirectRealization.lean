import ZaremskySimplicialComplex
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace Zaremsky
namespace DirectRealization

/-- A finite cube, written in all vertex coordinates by filling with zeros
outside `A`. Its topology is the subspace topology in the product of real lines. -/
def Cube {V : Type} (A : Finset V) :=
  {t : V → ℝ // (∀ v, t v ∈ Set.Icc 0 1) ∧ (∀ v, v ∉ A → t v = 0)}

instance {V : Type} (A : Finset V) : TopologicalSpace (Cube A) :=
  inferInstanceAs (TopologicalSpace {t : V → ℝ //
    (∀ v, t v ∈ Set.Icc 0 1) ∧ (∀ v, v ∉ A → t v = 0)})

/-- The functions to `[0,1]` with finite support. -/
structure FiniteCube (V : Type) where
  val : V → ℝ
  bounded : ∀ v, val v ∈ Set.Icc 0 1
  finiteSupport : ∃ A : Finset V, ∀ v, v ∉ A → val v = 0

def cubeInclusion {V : Type} (A : Finset V) (t : Cube A) : FiniteCube V :=
  ⟨t.val, t.property.1, A, t.property.2⟩

/-- The direct-limit (final) topology from the finite cubes. -/
instance {V : Type} : TopologicalSpace (FiniteCube V) :=
  ⨆ A : Finset V, TopologicalSpace.coinduced (cubeInclusion A) inferInstance

/-- The geometric realization, with the subspace topology from the
finite-support cube. The positive support is a face and has total weight 1. -/
abbrev Space {V : Type} (K : SimplicialComplex V) :=
  {t : FiniteCube V // ∃ s : Finset V, K.face s ∧
    (∀ v, v ∈ s ↔ 0 < t.val v) ∧ (∑ v ∈ s, t.val v) = 1}

end DirectRealization
end Zaremsky
