import ZaremskyEighthFinalCases

namespace Zaremsky.EighthRankSix
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.DiagonalFour Zaremsky.TailContainer
open Zaremsky.MaskChart Zaremsky.QuadraticWeight Zaremsky.MaskProjection
open Zaremsky.AffineEvaluationRank Zaremsky.EighthEqualPairs Zaremsky.OrthogonalCharts
open Zaremsky.EighthPhysical Zaremsky.ThirtyTwoReduction

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

/-- The rank-six quadratic carrier at denominator eight has a
ten-slot residue. Its annihilator has at least eight dimensions,
so pair-generation and the same seven-covered bound rule it out. -/
theorem bias_eight_impossible (F : Word→Int) (C : Chart F (8*256) 16 2)
    (hBias : GeneralCarrierSpectrum.bias C=8)
    (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : False := by
  classical
  let r := mask F 2048
  let L := VolumeRankOne.linear C.incl
  have hN : Fintype.card C.H=64 := C.card
  have hDim : Module.finrank Bit C.H=6 := by
    have h := Module.card_eq_pow_finrank (K:=Bit) (V:=C.H)
    rw [ZMod.card,hN] at h
    apply (Nat.pow_right_injective (by decide : 1<(2:Nat)))
    exact h.symm
  have hW : weight C.q=28 := by
    have H := bias_eq C.q
    change GeneralCarrierSpectrum.bias C=_ at H
    rw [hBias,hN] at H
    omega
  have hR (x : V) (hx : r x=1) : ∃ y,C.b+L y=x := by
    by_cases hh : ∃ y,x=C.b+C.incl y
    · obtain ⟨y,hy⟩ := hh
      exact ⟨y,hy.symm⟩
    · have H := C.off x hh
      change r x=0 at H
      exact (zero_ne_one (H.symm.trans hx)).elim
  have hEq : (fun y : C.H=>r (C.b+L y))=C.q := funext C.eval
  have hw : weight r=28 := by
    have H := chart_weight r C.b L C.injective hR
    rw [hEq] at H
    exact H.trans hW
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight r by omega)
  have ha' : r a=1 := (Finset.mem_filter.mp ha).2
  obtain ⟨x,hx⟩ := hR a ha'
  let W := directions r a
  have hSub : W≤LinearMap.range L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz⟩ := hR y hy
    refine ⟨z-x,?_⟩
    have H := L.toAddMonoidHom.map_sub z x
    change L (z-x)=L z-L x at H
    rw [H,←hz,←hx]
    abel
  have hFin := Submodule.finrank_mono hSub
  rw [LinearMap.finrank_range_of_inj (f:=L) C.injective,hDim] at hFin
  have hK := evaluation_rank r a ha'
  change affineRank r=Module.finrank Bit W+1 at hK
  have hA := ann_dim F a ha'
  change Module.finrank Bit (annihilator F a)+affineRank r=15 at hA
  have hdiv := ExcludeFour.raw_divisible_2048 F h0 hp hc hpos
  have hM := EighthMask.paired_mass F h0 hpos hdiv
  change weight r+2*residual F=48 at hM
  exact EighthManyGood.cannot_span_pairs F a h0 hp hc hpos hdiv
    (by omega) (by omega) (by omega) (by omega)

/-- Only a dominated four-flat or the rank-four quadratic correction
remains before the quarter endpoint applies. -/
theorem remaining (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%4096=0) ∨ Nonempty (FlatWitness F 16) ∨
    ∃ C : Chart F (8*256) 16 2, QuadraticPolar.hasPolar C.q ∧ GeneralCarrierSpectrum.bias C=16 := by
  rcases EighthFinalCases.remaining F h0 hp hc hpos with h|h|⟨C,hq,hb⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  rcases hb with hb|hb
  · exact (bias_eight_impossible F C hb h0 hp hc hpos).elim
  · exact Or.inr (Or.inr ⟨C,hq,hb⟩)

#print axioms bias_eight_impossible
#print axioms remaining
end Zaremsky.EighthRankSix
