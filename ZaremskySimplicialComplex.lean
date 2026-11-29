import Mathlib.Data.Finset.Basic

namespace Zaremsky

/-- An abstract simplicial complex on vertices of type `V`. Its faces
are finite sets, including the empty set and every subset of a face. -/
structure SimplicialComplex (V : Type) where
  face : Finset V → Prop
  empty : face ∅
  down : ∀ {s t}, face t → s ⊆ t → face s

namespace Simplicial

/-- The existing proof notation for the same simplicial complex type. -/
abbrev Complex := SimplicialComplex

end Simplicial
end Zaremsky
