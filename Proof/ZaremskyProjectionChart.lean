import ZaremskyAffineEvaluationRank

namespace Zaremsky.ProjectionChart
open Zaremsky.AffineBaseline Zaremsky.ProjectionRanks Zaremsky.AffineEvaluationRank

variable {A : Type*} [AddCommGroup A] [Module Bit A]

/-- An odd mask, translated to a point of its support and restricted to
the span of its differences, has a faithful full affine evaluation. -/
theorem span_faithful (r : A→Bit) (a : A) (ha : r a=1) :
    Function.Injective (evaluation (fun x : directions r a=>r (a+x.val))) := by
  let W := directions r a
  let S : W→Bit := fun x=>r (a+x.val)
  let T := evaluation S
  change Function.Injective T
  intro f g he
  apply Prod.ext
  · ext x
    have hC : f.2=g.2 := by
      have hc : S 0=1 := by simp [S,ha]
      have H := congrFun he ⟨0,hc⟩
      change f.1 0+f.2=g.1 0+g.2 at H
      simpa using H
    -- The coordinate difference factors through W's generating directions.
    let H : W→+Bit := f.1.toAddMonoidHom-g.1.toAddMonoidHom
    have hGen (y : A) (hy : r y=1) :
        H (⟨y-a,Submodule.subset_span ⟨y,hy,rfl⟩⟩:W)=0 := by
      let z : W := ⟨y-a,Submodule.subset_span ⟨y,hy,rfl⟩⟩
      have hz : S z=1 := by
        change r (a+(y-a))=1
        rwa [add_comm,sub_add_cancel]
      have hh := congrFun he ⟨z,hz⟩
      change f.1 z+f.2=g.1 z+g.2 at hh
      rw [hC] at hh
      change f.1 z-g.1 z=0
      exact sub_eq_zero.mpr (add_right_cancel hh)
    have hAll : ∀ z : A,(hz : z∈W) → H ⟨z,hz⟩=0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y,hy,rfl⟩ := hx
        exact hGen y hy
      | zero => exact H.map_zero
      | add x y hx hy hx0 hy0 =>
        change H (⟨x,hx⟩+⟨y,hy⟩)=0
        rw [map_add,hx0,hy0,add_zero]
      | smul b x hx h0 =>
        have hb : ∀ z : Bit,z=0 ∨ z=1 := by decide
        rcases hb b with rfl|rfl
        · have hZ : (⟨(0:Bit) • x,W.smul_mem 0 hx⟩:W)=0 := Subtype.ext (zero_smul Bit x)
          rw [hZ,H.map_zero]
        · simpa using h0
    exact sub_eq_zero.mp (hAll x.val x.property)
  · have hc : S 0=1 := by simp [S,ha]
    have H := congrFun he ⟨0,hc⟩
    change f.1 0+f.2=g.1 0+g.2 at H
    simpa using H

#print axioms span_faithful
end Zaremsky.ProjectionChart
