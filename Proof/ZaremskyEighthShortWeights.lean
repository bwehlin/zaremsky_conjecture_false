import ZaremskyProjectionFlat

namespace Zaremsky.EighthShortWeights
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.CubicSlices
open Zaremsky.AffineEvaluationRank Zaremsky.OrthogonalCharts Zaremsky.MaskProjection
open Zaremsky.QuadraticWeight Zaremsky.DiagonalFour Zaremsky.Fourier Zaremsky.TailContainer
open Zaremsky.MaskChart Zaremsky.ShortMaskRanks

set_option maxRecDepth 4096

/-- No original candidate with a nonempty odd mask of size below
32 has weight other than 16, 24, or 28. The abstract weight-30 mask
is the symmetric difference of two transverse four-flats, already
ruled out by the signed Fourier-norm obstruction. -/
theorem short_weights (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2) (hpos : ∀ a∈labels,0≤walsh F a)
    (hd : degree 10 (mask F 2048))
    (hp : 0<weight (mask F 2048)) (hs : weight (mask F 2048)<32) :
    weight (mask F 2048)=16 ∨ weight (mask F 2048)=24 ∨ weight (mask F 2048)=28 := by
  classical
  let r := mask F 2048
  have ho := mask_orthogonal F hd
  rcases short r ho hp hs with h|h|h|h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr h.1)
  · exfalso
    have hrank := h.2.1
    have hsize := h.1
    obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
    have hA : r a=1 := (Finset.mem_filter.mp ha).2
    let W := directions r a
    letI : Fintype W := Fintype.ofFinite W
    let q : W→Bit := fun x=>r (a+x.val)
    have hQ := restrict 3 r ho a W.subtype Subtype.val_injective (span_support r a)
    have hWeight : weight q=30 := (chart_weight r a W.subtype Subtype.val_injective (span_support r a)).symm.trans hsize
    have hK : affineRank r=Module.finrank Bit W+1 := evaluation_rank r a hA
    have hn : Module.finrank Bit W=8 := by omega
    have hc : Fintype.card W=256 := by
      rw [Module.card_eq_pow_finrank (K:=Bit) (V:=W),ZMod.card,hn]
      decide
    have hdeg := (BinaryDegreeDuality.dual q 3 hQ).1 (show 3<Module.finrank Bit W by omega)
    change degree (Module.finrank Bit W-1-3) q at hdeg
    rw [hn] at hdeg
    let C : Chart F 2048 16 4 := {
      H := W
      incl := W.subtype.toAddMonoidHom
      injective := Subtype.val_injective
      b := a
      q := q
      card := hc
      degree := hdeg
      hweight := by rw [hWeight]; decide
      eval := fun _=>rfl
      off := by
        intro x hx
        rcases (by decide : ∀ z : Bit,z=0 ∨ z=1) (r x) with h|h
        · exact h
        · obtain ⟨y,hy⟩ := span_support r a x h
          exact (hx ⟨y,hy.symm⟩).elim }
    have hT : GeneralPlane.TwoFlats 4 q := by
      apply (StrictMaskClassification.classify 4 (by decide) q hdeg (by omega) (by rw [hc,hWeight]; decide)).resolve_left
      exact ShortTwoFlats.no_hyperplane q (ProjectionChart.span_faithful r a hA)
    exact MaskFlatExclusion.two C (by decide) (by decide) (by decide) h0 hpos hpar hT

#print axioms short_weights
end Zaremsky.EighthShortWeights
