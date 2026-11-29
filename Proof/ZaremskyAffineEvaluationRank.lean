import ZaremskyProjectionBudget

namespace Zaremsky.AffineEvaluationRank
open Zaremsky.ProjectionRanks Zaremsky.AffineBaseline

variable {A : Type*} [Fintype A] [AddCommGroup A] [Module Bit A]

def directions (r : A→Bit) (a : A) : Submodule Bit A :=
  Submodule.span Bit {x | ∃ y,r y=1 ∧ x=y-a}

/-- The affine evaluation rank counts one constant dimension plus
the dimension of the span of all differences from a marked point. -/
theorem evaluation_rank (r : A→Bit) (a : A) (ha : r a=1) :
    Module.finrank Bit ↥(LinearMap.range (evaluation r)) =
      Module.finrank Bit (directions r a)+1 := by
  let N : Submodule Bit (Affine A) := LinearMap.ker (evaluation r)
  let W := directions r a
  have cv (f : N) (x : A) (hx : r x=1) : value f.val x=0 :=
    congrFun (LinearMap.mem_ker.mp f.property) ⟨x,hx⟩
  let T : N→ₗ[Bit] W.dualAnnihilator :=
    { toFun := fun f => ⟨f.val.1,by
        apply (Submodule.mem_dualAnnihilator _).mpr
        have h : W≤LinearMap.ker f.val.1 := by
          apply Submodule.span_le.mpr
          rintro _ ⟨y,hy,rfl⟩
          apply LinearMap.mem_ker.mpr
          have H : f.val.1 y=f.val.1 a := add_right_cancel ((cv f y hy).trans (cv f a ha).symm)
          exact (f.val.1.toAddMonoidHom.map_sub y a).trans (sub_eq_zero.mpr H)
        exact fun x hx => LinearMap.mem_ker.mp (h hx)⟩
      map_add' := fun f g => Subtype.ext rfl
      map_smul' := fun c f => Subtype.ext rfl }
  have hI : Function.Injective T := by
    intro f g he
    have h1 : f.val.1=g.val.1 := congrArg Subtype.val he
    have h2 : f.val.2=g.val.2 := by
      have h : f.val.1 a+f.val.2=g.val.1 a+g.val.2 := (cv f a ha).trans (cv g a ha).symm
      rw [h1] at h
      exact add_left_cancel h
    exact Subtype.ext (Prod.ext h1 h2)
  have hS : Function.Surjective T := by
    intro g
    let f : Affine A := (g.val,-g.val a)
    have hf : f∈N := by
      apply LinearMap.mem_ker.mpr
      funext x
      have hd : x.val-a∈W := Submodule.subset_span ⟨x.val,x.property,rfl⟩
      have he := (Submodule.mem_dualAnnihilator _).mp g.property _ hd
      change g.val x.val+-g.val a=0
      exact (sub_eq_add_neg (g.val x.val) (g.val a)).symm.trans
        ((g.val.toAddMonoidHom.map_sub x.val a).symm.trans he)
    exact ⟨⟨f,hf⟩,Subtype.ext rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (evaluation r)
  rw [Module.finrank_prod,Subspace.dual_finrank_eq,Module.finrank_self] at h1
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have h3 := (LinearEquiv.ofBijective T ⟨hI,hS⟩).finrank_eq
  change Module.finrank Bit N=Module.finrank Bit W.dualAnnihilator at h3
  change Module.finrank Bit ↥(LinearMap.range (evaluation r))+Module.finrank Bit N=
    Module.finrank Bit A+1 at h1
  change Module.finrank Bit W+Module.finrank Bit W.dualAnnihilator=Module.finrank Bit A at h2
  change Module.finrank Bit ↥(LinearMap.range (evaluation r))=Module.finrank Bit W+1
  omega

/-- In a spanning product chart, the projection drops affine
dimension by one plus the rank of the doubled-center normal code. -/
theorem projection_rank_drop (r : A×Bit→Bit) (hr : CubicOrthogonal.Orthogonal 3 r)
    (hSpan : Function.Injective (evaluation r)) (x : A) (hx : OddProjection.odd r x=1) :
    ∃ v : Nat, Module.finrank Bit A+1=
      1+Module.finrank Bit (directions (OddProjection.odd r) x)+v ∧
      let j := Fintype.card {a // OddProjection.double r a=1}
      2*v≤j ∧ (1≤v → 4≤j) ∧ (2≤v → 6≤j) ∧ (3≤v → v+4≤j) := by
  have h := ProjectionBudget.bound r hr (ProjectionBudget.faithful_of_spanning r hSpan)
  dsimp only at h
  rcases h with ⟨hK,h2,h4,h6,h7⟩
  have hR := evaluation_rank (OddProjection.odd r) x hx
  rw [hR,add_comm (Module.finrank Bit (directions (OddProjection.odd r) x)) 1] at hK
  exact ⟨_,hK,h2,h4,h6,h7⟩

#print axioms evaluation_rank
#print axioms projection_rank_drop
end Zaremsky.AffineEvaluationRank
