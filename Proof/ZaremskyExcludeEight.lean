import ZaremskyQuinticSupported
import ZaremskyRemainingDenominators

namespace Zaremsky.ExcludeEight
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.QuadraticWeight
open Zaremsky.QuinticFlatObstructions Zaremsky.QuinticCaseSplit

/-- The original hypotheses rule out least denominator 256. Both a
hyperplane carrier and the two-plane chart have been excluded symbolically. -/
theorem candidate_raw_divisible_one_twenty_eight (F : Word→Int)
    (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    ∀ a∈labels,walsh F a%128=0 := by
  rcases candidate_chart F h0 hpar hcap hpos with h|h
  · exact h
  exfalso
  obtain ⟨C⟩ := h
  let r := fun x : C.H => oddMask F (C.b+C.E (x,(1,1)))
  have hc : CubicSlices.degree 4 r ∧ 256<weight r ∧ weight r<512 := C.hex
  rcases QuarticClassification.support_or_flats r hc.1 (by omega) (by rw [C.hcard]; omega) with hs|ht
  · obtain ⟨ℓ,a,hℓ,h⟩ := hs
    exact QuinticSupported.impossible C ℓ a hℓ h
  · exact QuinticDisjoint.impossible C h0 hpos hpar ht

/-- The remaining Fourier implication after excluding least denominator
256. The five possible least denominators are 8, 16, 32, 64, and 128. -/
def Remaining : Prop :=
  ∀ F : Word → Int,
    F FlatRemoval.origin=6 →
    (∀ x∈labels,F x%2=w x%2) →
    (∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x)) →
    (∀ x∈labels,0≤walsh F x) →
    (∀ x∈labels,walsh F x%128=0) →
    ∀ x∈labels,walsh F x%4096=0

theorem remaining_implies_previous (hmid : Remaining) : IntermediateDenominators := by
  intro F h0 hpar hcap hpos _
  exact hmid F h0 hpar hcap hpos (candidate_raw_divisible_one_twenty_eight F h0 hpar hcap hpos)

open Simplicial Simplicial.FiniteSupport BoxSmith

theorem original_manhattan_rips_noncontractible_of_remaining
    (hmid : Remaining) :
    ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) :=
  original_manhattan_rips_noncontractible_of_intermediate_denominators (remaining_implies_previous hmid)

#print axioms candidate_raw_divisible_one_twenty_eight
#print axioms original_manhattan_rips_noncontractible_of_remaining
end Zaremsky.ExcludeEight
