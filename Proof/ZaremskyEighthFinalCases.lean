import ZaremskyEighthManyGood
import ZaremskyEighthLowShapes

namespace Zaremsky.EighthFinalCases
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.DiagonalFour
open Zaremsky.TailContainer Zaremsky.MaskChart Zaremsky.QuadraticWeight
open Zaremsky.MaskProjection Zaremsky.CubicOrthogonal Zaremsky.EighthEqualPairs
open Zaremsky.EighthPhysical Zaremsky.ThirtyTwoReduction

set_option maxRecDepth 4096

/-- The denominator-eight Fourier obstruction now reduces to three
geometric configurations: a dominated sixteen-point flat, or one of
two positive-bias corrections on a 64-point quadratic carrier. -/
theorem remaining (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%4096=0) ∨ Nonempty (FlatWitness F 16) ∨
    ∃ C : Chart F (8*256) 16 2, QuadraticPolar.hasPolar C.q ∧
      (GeneralCarrierSpectrum.bias C=8 ∨ GeneralCarrierSpectrum.bias C=16) := by
  let r := mask F 2048
  by_cases hS : weight r<32
  · exact EighthLowShapes.strict_shapes F h0 hp hc hpos hS
  have hdiv := ExcludeFour.raw_divisible_2048 F h0 hp hc hpos
  rcases EighthMiddleExclusion.remaining F h0 hp hc hpos with hQ|hW
  · exact Or.inl hQ
  have hBig : weight r=32 ∨ weight r=34 := by
    change weight r=16 ∨ weight r=24 ∨ weight r=28 ∨ weight r=32 ∨ weight r=34 at hW
    omega
  have hd : CubicSlices.degree 10 r := by
    rcases EighthMask.candidate F h0 hp hc hpos with hQ|h
    · have H : r=0 := EighthMiddleExclusion.mask_zero_of_quarter F hQ
      rw [H] at hS
      have hZ : weight (0:V→Bit)=0 := by simp [weight]
      omega
    · exact h.1
  have hO := mask_orthogonal F hd
  have hMass := EighthMask.paired_mass F h0 hpos hdiv
  change weight r+2*residual F=48 at hMass
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight r by omega)
  have hA : r a=1 := (Finset.mem_filter.mp ha).2
  have hDim := ann_dim F a hA
  change Module.finrank Bit (annihilator F a)+affineRank r=15 at hDim
  have hBad (hr : affineRank r≤9) : False :=
    EighthManyGood.cannot_span_pairs F a h0 hp hc hpos hdiv
      (by omega) (by omega) (by omega) (by omega)
  rcases hBig with h|h
  · by_cases hRank : affineRank r≤9
    · exact (hBad hRank).elim
    obtain ⟨fl⟩ := ProjectionFlat.rank_nine_32_contains_flat r hO h (by omega)
    exact Or.inr (Or.inl (ProjectionFlat.dominated F hpos fl))
  · exact (hBad (ShortMaskSharp.rank34 r hO h)).elim

#print axioms remaining
end Zaremsky.EighthFinalCases
