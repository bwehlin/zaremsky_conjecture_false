import ZaremskyLastObstruction
import ZaremskyProfileContradiction

namespace Zaremsky.LastObstruction
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ThirtyTwoReduction
open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport Zaremsky.BoxSmith

/-- A dominated sixteen-point affine flat would give a ternary model,
whose rank and phase-independent vanishing conditions are incompatible. -/
theorem no_four_flat : NoFourFlat := by
  intro F h0 hp hc _ hw
  obtain ⟨D⟩ := hw
  obtain ⟨W⟩ := TernaryModel.actual F D h0 hp hc
  exact ProfileContradiction.no_model W.model

/-- The integer Walsh-rigidity lemma in the arithmetic normalization.
Every label is saturated up to sign, not only the labels where w is positive. -/
theorem fourier_rigidity_at_origin (F : Word→Int)
    (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    ∀ a∈labels,F a=w a ∨ F a= -w a :=
  QuarterRigidity.original_divisible F h0 hp hc hpos
    (quarter_of_no_flat no_four_flat F h0 hp hc hpos
      (ExcludeFour.raw_divisible_2048 F h0 hp hc hpos))

theorem fourier_rigidity : FourierRigidity := by
  intro F hz hp hc hpos a ha _
  exact fourier_rigidity_at_origin F (hz _ FlatRemoval.origin_mem (by decide)) hp hc hpos a ha

/-- The original, unsubdivided finite box has nonzero reduced mod-two homology. -/
theorem original_manhattan_box_nonacyclic :
    ¬ FiniteSupport.Acyclic (cliqueComplex adjacent) :=
  BoxSmith.original_manhattan_box_nonacyclic fourier_rigidity

/-- The original, unsubdivided Manhattan lattice Rips complex
has nonzero reduced mod-two homology. -/
theorem original_manhattan_lattice_nonacyclic :
    ¬ FiniteSupport.Acyclic (cliqueComplex latticeAdj) :=
  BoxSmith.original_manhattan_lattice_nonacyclic fourier_rigidity

/-- The original Manhattan lattice Rips complex is not contractible. -/
theorem original_manhattan_rips_noncontractible :
    ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) :=
  original_manhattan_rips_noncontractible_of_no_four_flat no_four_flat

#print axioms no_four_flat
#print axioms fourier_rigidity_at_origin
#print axioms original_manhattan_box_nonacyclic
#print axioms original_manhattan_lattice_nonacyclic
#print axioms original_manhattan_rips_noncontractible
end Zaremsky.LastObstruction
