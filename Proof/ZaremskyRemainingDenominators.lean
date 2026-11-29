import ZaremskyQuarterRigidity
import ZaremskyExcludeNine
import ZaremskyGeometricCounterexample

namespace Zaremsky
open Fourier

/-- The precise remaining arithmetic implication: every original
candidate whose raw spectrum is a multiple of 64 has raw spectrum a
multiple of 4096. No geometric or quarter-spectrum assertion remains
as a hypothesis. -/
def IntermediateDenominators : Prop :=
  ∀ F : Word → Int,
    F FlatRemoval.origin=6 →
    (∀ x∈labels,F x%2=w x%2) →
    (∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x)) →
    (∀ x∈labels,0≤walsh F x) →
    (∀ x∈labels,walsh F x%64=0) →
    ∀ x∈labels,walsh F x%4096=0

theorem fourier_rigidity_of_intermediate_denominators
    (hmid : IntermediateDenominators) : FourierRigidity := by
  intro F hzero hpar hcap hpos x hx _
  have h0 : F FlatRemoval.origin=6 :=
    hzero _ FlatRemoval.origin_mem (by decide)
  exact QuarterRigidity.original_divisible F h0 hpar hcap hpos
    (hmid F h0 hpar hcap hpos (ExcludeNine.candidate_raw_divisible_sixty_four F h0 hpar hcap hpos))
    x hx

namespace BoxSmith
open Simplicial Simplicial.FiniteSupport

theorem original_manhattan_rips_noncontractible_of_intermediate_denominators
    (hmid : IntermediateDenominators) :
    ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) :=
  original_manhattan_rips_noncontractible (fourier_rigidity_of_intermediate_denominators hmid)

#print axioms fourier_rigidity_of_intermediate_denominators
#print axioms original_manhattan_rips_noncontractible_of_intermediate_denominators
end BoxSmith
end Zaremsky
