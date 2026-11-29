import ZaremskyEighthSignLaw
import ZaremskyOutsideBounds

namespace Zaremsky.EighthMiddleExclusion
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.DiagonalFour Zaremsky.CubicOrthogonal Zaremsky.CubicSlices
open Zaremsky.Fourier Zaremsky.TailContainer Zaremsky.MaskChart Zaremsky.QuadraticWeight
open Zaremsky.MaskProjection Zaremsky.EighthEqualPairs Zaremsky.EighthSignLaw Zaremsky.EighthPhysical
open Zaremsky.RecoveryCandidate

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem mask_zero_of_quarter (F : Word→Int) (h : ∀ a∈labels,walsh F a%4096=0) :
    mask F 2048=0 := by
  funext a
  change ((walsh F (encode a).val/2048 : Int):Bit)=0
  exact (ZMod.intCast_eq_intCast_iff' _ 0 2).mpr (by have H := h _ (encode a).property; omega)

/-- The rank-tight masks of weights 36, 38 and 40 violate
the original distinct-triple constraints. -/
theorem middle_impossible (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a)
    (hW : weight (mask F 2048)=36 ∨ weight (mask F 2048)=38 ∨ weight (mask F 2048)=40) : False := by
  let r := mask F 2048
  change weight r=36 ∨ weight r=38 ∨ weight r=40 at hW
  have hdiv := ExcludeFour.raw_divisible_2048 F h0 hp hc hpos
  have hD : degree 10 r := by
    rcases EighthMask.candidate F h0 hp hc hpos with h|hd
    · have hzero : r=0 := mask_zero_of_quarter F h
      rw [hzero] at hW
      have hz : weight (0:V→Bit)=0 := by simp [weight]
      omega
    · exact hd.1
  have hO := mask_orthogonal F hD
  have hMass := EighthMask.paired_mass F h0 hpos hdiv
  change weight r+2*residual F=48 at hMass
  have hM : residual F=4 ∨ residual F=5 ∨ residual F=6 := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight r by omega)
  have hA : r a=1 := (Finset.mem_filter.mp ha).2
  have hLow := EighthAnnihilator.rank_lower F a hA h0 hpos hdiv hc (by omega) (by omega)
  change 16≤affineRank r+residual F at hLow
  have hEq : affineRank r+residual F=16 := by
    rcases hW with h|h|h
    · have H := ShortMaskSharp.rank36 r hO h
      omega
    · have H := ShortMaskSharp.rank38 r hO h
      omega
    · have H := LongMaskRanks.rank40 r hO h
      omega
  obtain ⟨B,hB,hPairs⟩ := equal_pairs F a hA h0 hpos hdiv hc (by omega) (by omega) hEq
  let M := signLaw F h0 hp hc hpos hdiv
  have hGood : ∀ i∈B,∀ j∈B,i≠j → M.good i j := fun i hi j hj h =>
    signLaw_good F h0 hp hc hpos hdiv i j h (hPairs i hi j hj h).1
  exact OutsideBounds.impossible M B (by decide) (by omega) hGood hB.symm

/-- All remaining denominator-eight masks have one of exactly five
allowed sizes, unless the raw spectrum is already quarter-integral. -/
theorem remaining (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%4096=0) ∨
    (weight (mask F 2048)=16 ∨ weight (mask F 2048)=24 ∨ weight (mask F 2048)=28 ∨
     weight (mask F 2048)=32 ∨ weight (mask F 2048)=34) := by
  rcases EighthMask.candidate F h0 hp hc hpos with h|⟨hd,hmin,hmax,heven⟩
  · exact Or.inl h
  right
  by_cases hs : weight (mask F 2048)<32
  · obtain h|h|h := EighthShortWeights.short_weights F h0 hp hpos hd (by omega) hs
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  have hcap := FinishMaskRanks.weight_le40 F h0 hp hc hpos
  by_cases h : weight (mask F 2048)=32 ∨ weight (mask F 2048)=34
  · exact Or.inr (Or.inr (Or.inr h))
  exact (middle_impossible F h0 hp hc hpos (by omega)).elim

#print axioms middle_impossible
#print axioms remaining
end Zaremsky.EighthMiddleExclusion
