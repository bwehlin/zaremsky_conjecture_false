import ZaremskyUnconditional

namespace Zaremsky
open scoped BigOperators
open Simplicial Simplicial.FiniteSupport

/-- Closed Manhattan Rips complex on the ordinary coordinate presentation
of the integer lattice. The coordinate index type is literally `Fin n`. -/
def manhattanRips (n r : ℕ) : Complex (Fin n → ℤ) :=
  cliqueComplex (fun p q => (∑ i : Fin n, |p i - q i|) ≤ (r : ℤ))

/-- Zaremsky's conjecture: the closed Manhattan Rips complex of the
integer lattice is contractible whenever the radius is at least its
positive dimension. -/
def ZaremskyConjecture : Prop :=
  ∀ n r : ℕ, 0 < n → n ≤ r →
    ContractibleSpace (WeakRealization (manhattanRips n r))

noncomputable section

private def axes : BoxSmith.Axis ≃ Fin 15943 :=
  Fintype.equivFinOfCardEq BoxSmith.axis_count

private def toCoordinates (p : BoxSmith.Lattice) : Fin 15943 → ℤ :=
  fun i => p (axes.symm i)

private def fromCoordinates (p : Fin 15943 → ℤ) : BoxSmith.Lattice :=
  fun i => p (axes i)

private theorem leftInv : Function.LeftInverse fromCoordinates toCoordinates := by
  intro x
  funext i
  simp [fromCoordinates,toCoordinates]

private theorem rightInv : Function.RightInverse fromCoordinates toCoordinates := by
  intro x
  funext i
  simp [fromCoordinates,toCoordinates]

private theorem distance (p q : BoxSmith.Lattice) :
    (∑ i : Fin 15943, |toCoordinates p i - toCoordinates q i|)=BoxSmith.manhattan p q := by
  change (∑ i : Fin 15943, |p (axes.symm i) - q (axes.symm i)|)=_
  rw [Equiv.sum_comp axes.symm (fun a=>|p a-q a|)]
  simp only [BoxSmith.manhattan, Δ,abs_eq_max_neg,neg_sub]

private def forward :
    Map (cliqueComplex BoxSmith.latticeAdj) (manhattanRips 15943 18462) := by
  classical
  exact {
    toFun := toCoordinates
    face := by
      intro s _ hs a ha b hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
      change (∑ i : Fin 15943, |toCoordinates p i-toCoordinates q i|)≤18462
      rw [distance]
      exact hs p hp q hq }

private def backward :
    Map (manhattanRips 15943 18462) (cliqueComplex BoxSmith.latticeAdj) := by
  classical
  exact {
    toFun := fromCoordinates
    face := by
      intro s _ hs a ha b hb
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
      change BoxSmith.manhattan (fromCoordinates p) (fromCoordinates q)≤18462
      rw [←distance,rightInv p,rightInv q]
      exact hs p hp q hq }

/-- The concrete counterexample in ordinary `Fin n → ℤ` coordinates. -/
theorem manhattanRips_15943_18462_not_contractible :
    ¬ ContractibleSpace (WeakRealization (manhattanRips 15943 18462)) := by
  intro hc
  apply LastObstruction.original_manhattan_rips_noncontractible
  exact contractible_of_topological_retract (affine forward) (affine backward)
    (affine_retract forward backward leftInv) hc

/-- The concrete counterexample has a mod-two cycle that is not a boundary. -/
theorem manhattanRips_15943_18462_nonacyclic :
    ¬ Acyclic (manhattanRips 15943 18462) := fun h =>
  LastObstruction.original_manhattan_lattice_nonacyclic (retract_acyclic forward backward leftInv h)

/-- The counterexample with its vertex type, distance, and radius written out. -/
theorem zaremsky_explicit_counterexample :
    ¬ ContractibleSpace
      (WeakRealization (cliqueComplex
        (fun p q : Fin 15943 → ℤ =>
          (∑ i : Fin 15943, |p i - q i|) ≤ (18462 : ℤ)))) :=
  manhattanRips_15943_18462_not_contractible

/-- The conjecture is false. The witnesses are dimension 15943 and radius 18462. -/
theorem zaremsky_conjecture_false : ¬ ZaremskyConjecture := by
  intro conjecture
  exact manhattanRips_15943_18462_not_contractible (conjecture 15943 18462 (by decide) (by decide))

#print axioms zaremsky_explicit_counterexample
#print axioms zaremsky_conjecture_false
end
end Zaremsky
