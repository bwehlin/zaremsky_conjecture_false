import ZaremskyEighthRankFourCorrection

namespace Zaremsky.LastObstruction
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ThirtyTwoReduction
open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport Zaremsky.BoxSmith

/-- The only remaining hypothesis in the original lattice proof. -/
def NoFourFlat : Prop := ∀ F : Word→Int,
    F FlatRemoval.origin=6 →
    (∀ a∈labels,F a%2=w a%2) →
    (∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a)) →
    (∀ a∈labels,0≤walsh F a) →
    ¬ Nonempty (FlatWitness F 16)

theorem quarter_of_no_flat (h : NoFourFlat) : ExcludeFour.Remaining := by
  intro F h0 hp hc hpos _
  exact (EighthRankFourCorrection.remaining F h0 hp hc hpos).resolve_right (h F h0 hp hc hpos)

theorem original_manhattan_rips_noncontractible_of_no_four_flat (h : NoFourFlat) :
    ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) :=
  ExcludeFour.original_manhattan_rips_noncontractible_of_remaining (quarter_of_no_flat h)

#print axioms original_manhattan_rips_noncontractible_of_no_four_flat
end Zaremsky.LastObstruction
