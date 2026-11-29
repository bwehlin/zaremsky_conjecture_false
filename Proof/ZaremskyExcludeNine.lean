import ZaremskyQuarticFlatCases
import ZaremskyQuarticQuadraticCase

namespace Zaremsky.ExcludeNine
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight

/-- Normalized denominator 2^9 is excluded without enumerating any masks. -/
theorem candidate_raw_divisible_sixty_four (F : Word → Int)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, F a%2=w a%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh F a) :
    ∀ a ∈ labels, walsh F a%64=0 := by
  rcases QuarticChart.candidate_chart F h0 hpar hcap hpos with h | h
  · exact h
  exfalso
  obtain ⟨C⟩ := h
  have hW := C.hweight
  rcases CubicNormalForm.low_weight_classification C.q C.hdegree (by omega)
    (by rw [C.hcard]; omega) with ⟨_,h⟩ | h | h
  · exact QuarticFlatCases.minimal_impossible C h0 hpos hpar hcap h
  · obtain ⟨P⟩ := QuarticQuadraticCase.extract_carrier C h
    exact QuarticQuadraticCase.impossible P h0 hpar hcap hpos
  · exact QuarticFlatCases.disjoint_impossible C h0 hpos hpar h

#print axioms candidate_raw_divisible_sixty_four
end Zaremsky.ExcludeNine
