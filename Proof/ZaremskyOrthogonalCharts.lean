import ZaremskyProjectionChart

namespace Zaremsky.OrthogonalCharts
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.CubicSlices
open Zaremsky.AffineEvaluationRank Zaremsky.QuadraticWeight

variable {A B : Type*} [AddCommGroup A] [Module Bit A] [Fintype A]
  [AddCommGroup B] [Module Bit B] [Fintype B]

/-- A supported mask and its chart have the same weighted sums. -/
theorem sum_chart (r : A→Bit) (a : A) (e : B→ₗ[Bit] A) (he : Function.Injective e)
    (hR : ∀ x, r x=1 → ∃ y, a+e y=x) (g : A→Bit) :
    (∑ x : A, r x*g x)=∑ y : B, r (a+e y)*g (a+e y) := by
  classical
  let m : B ↪ A := ⟨fun y=>a+e y,fun _ _ h=>he (add_left_cancel h)⟩
  let S := (Finset.univ : Finset B).map m
  have hzero (x : A) (_ : x∈Finset.univ) (hx : x∉S) : r x*g x=0 := by
    have hb : ∀ b : Bit, b=0 ∨ b=1 := by decide
    rcases hb (r x) with h|h
    · rw [h,zero_mul]
    obtain ⟨y,hy⟩ := hR x h
    exact (hx (Finset.mem_map.mpr ⟨y,Finset.mem_univ _,hy⟩)).elim
  calc
    _ = ∑ x∈S,r x*g x := (Finset.sum_subset (Finset.subset_univ S) hzero).symm
    _ = _ := Finset.sum_map _ _ _

/-- An affine restriction carrying the support preserves orthogonality,
using a left inverse to extend arbitrary polynomial tests. -/
theorem restrict (n : Nat) (r : A→Bit) (hr : Orthogonal n r)
    (a : A) (e : B→ₗ[Bit] A) (he : Function.Injective e)
    (hR : ∀ x,r x=1 → ∃ y,a+e y=x) :
    Orthogonal n (fun y=>r (a+e y)) := by
  classical
  obtain ⟨p,hp⟩ := e.exists_leftInverse_of_injective ((LinearMap.ker_eq_bot (f:=e)).mpr he)
  intro f hf
  let g : A→Bit := fun x=>f (p ((-a)+x))
  have hg : degree n g := by
    have H := degree_affine_pull n hf p.toAddMonoidHom (p (-a))
    simpa only [g,map_add,LinearMap.toAddMonoidHom_coe] using H
  have h := hr g hg
  rw [sum_chart r a e he hR g] at h
  have hpt (y : B) : g (a+e y)=f y := by
    change f (p ((-a)+(a+e y)))=f y
    rw [←add_assoc,neg_add_cancel,zero_add]
    exact congrArg f (DFunLike.congr_fun hp y)
  simpa only [hpt] using h

theorem chart_weight (r : A→Bit) (a : A) (e : B→ₗ[Bit] A) (he : Function.Injective e)
    (hR : ∀ x,r x=1 → ∃ y,a+e y=x) :
    weight r=weight (fun y=>r (a+e y)) := by
  classical
  let m : B ↪ A := ⟨fun y=>a+e y,fun _ _ h=>he (add_left_cancel h)⟩
  have H : (Finset.univ.filter (fun y : B=>r (a+e y)=1)).map m =
      (Finset.univ.filter (fun x : A=>r x=1)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ (Finset.mem_filter.mp hy).2⟩
    · intro hx
      have hx' := (Finset.mem_filter.mp hx).2
      obtain ⟨y,hy⟩ := hR x hx'
      exact Finset.mem_map.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy.symm ▸ hx'⟩,hy⟩
  unfold weight
  rw [←H,Finset.card_map]

omit [Fintype A] in
theorem span_support (r : A→Bit) (a : A) :
    ∀ x,r x=1 → ∃ y : directions r a,a+(directions r a).subtype y=x := by
  intro x hx
  refine ⟨⟨x-a,Submodule.subset_span ⟨x,hx,rfl⟩⟩,?_⟩
  change a+(x-a)=x
  rw [add_comm,sub_add_cancel]

#print axioms restrict
#print axioms chart_weight
end Zaremsky.OrthogonalCharts
