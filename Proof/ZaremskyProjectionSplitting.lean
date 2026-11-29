import ZaremskyOrthogonalCharts

namespace Zaremsky.ProjectionSplitting
open Zaremsky.AffineBaseline Zaremsky.ProjectionRanks Zaremsky.AffineEvaluationRank
open Zaremsky.CubicOrthogonal Zaremsky.QuadraticWeight

variable {A : Type*} [AddCommGroup A] [Module Bit A]

/-- A selected nonzero direction is the second coordinate of a
linear product chart. -/
def split (l : A→ₗ[Bit] Bit) (t : A) (ht : l t=1) :
    (LinearMap.ker l × Bit) ≃ₗ[Bit] A where
  toFun y := y.1.val+y.2 • t
  invFun x := (⟨x-l x • t,by apply LinearMap.mem_ker.mpr; exact (l.toAddMonoidHom.map_sub x (l x • t)).trans (by simp [ht])⟩,l x)
  left_inv := by
    intro y
    have h : l (y.1.val+y.2 • t)=y.2 := by
      rw [map_add]
      change l y.1.val+l (y.2 • t)=y.2
      rw [LinearMap.mem_ker.mp y.1.property]
      simp [ht]
    apply Prod.ext
    · apply Subtype.ext
      change y.1.val+y.2 • t-l (y.1.val+y.2 • t) • t=y.1.val
      rw [h,add_sub_cancel_right]
    · exact h
  right_inv := fun x => sub_add_cancel x (l x • t)
  map_add' := by
    intro y z
    change y.1.val+z.1.val+(y.2+z.2) • t=(y.1.val+y.2 • t)+(z.1.val+z.2 • t)
    rw [add_smul,add_add_add_comm]
  map_smul' := by
    intro c y
    change c • y.1.val+(c*y.2) • t=c • (y.1.val+y.2 • t)
    rw [mul_smul,smul_add]

theorem split_one (l : A→ₗ[Bit] Bit) (t : A) (ht : l t=1)
    (x : LinearMap.ker l × Bit) :
    split l t ht x+t=split l t ht (x.1,x.2+1) := by
  change x.1.val+x.2 • t+t=x.1.val+(x.2+1) • t
  rw [add_smul,one_smul,add_assoc]

theorem split_faithful {B : Type*} [AddCommGroup B] [Module Bit B]
    (e : B≃ₗ[Bit] A) (r : A→Bit) (h : Function.Injective (evaluation r)) :
    Function.Injective (evaluation (r ∘ e)) := by
  intro f g hfg
  let F : Affine A := (f.1.comp e.symm.toLinearMap,f.2)
  let G : Affine A := (g.1.comp e.symm.toLinearMap,g.2)
  have hFG : F=G := by
    apply h
    funext a
    have H := congrFun hfg (⟨e.symm a.val,by
      change r (e (e.symm a.val))=1
      rw [e.apply_symm_apply]; exact a.property⟩ : {x // (r ∘ e) x=1})
    exact H
  apply Prod.ext
  · ext x
    have h := congrArg (fun i : Affine A=>i.1 (e x)) hFG
    simpa [F,G] using h
  · exact congrArg (fun i : Affine A=>i.2) hFG

#print axioms split
#print axioms split_faithful
end Zaremsky.ProjectionSplitting
