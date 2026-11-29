import ZaremskyProjectionFlat

namespace Zaremsky.CenterMoments
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.ProjectionRanks
open Zaremsky.OddProjection Zaremsky.MaskProjection

variable {A : Type*} [AddCommGroup A] [Module Bit A] [Fintype A]

abbrev Center (p : A×Bit→Bit) := {a // double p a=1}
abbrev CenterCode (p : A×Bit→Bit) := LinearMap.range (evaluation (double p))
abbrev CenterNormal (p : A×Bit→Bit) :=
  LinearMap.range ((evaluation (double p)).comp (LinearMap.ker (evaluation (odd p))).subtype)

private def total {I : Type*} [Fintype I] : (I→Bit)→ₗ[Bit] Bit where
  toFun f := ∑ i,f i
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [smul_eq_mul,Finset.mul_sum]

omit [AddCommGroup A] [Module Bit A] in
private theorem center_sum {p : A×Bit→Bit} (h : A→Bit) :
    (∑ x : Center p, h x.val)=∑ x : A,double p x*h x := by
  classical
  rw [←Finset.sum_subtype (Finset.univ.filter (fun x=>double p x=1)) (by intro a; simp)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have hb : ∀ z : Bit,z=0 ∨ z=1 := by decide
  rcases hb (double p x) with h'|h' <;> simp [h']

omit [Fintype A] in
private theorem code_normal {p : A×Bit→Bit} :
    CenterNormal p≤CenterCode p := by
  rintro _ ⟨f,rfl⟩
  exact ⟨f.val,rfl⟩

private theorem orthogonal_normal (p : A×Bit→Bit) (hO : Orthogonal 3 p)
    {f g : Center p→Bit} (hf : f∈CenterNormal p) (hg : g∈CenterCode p) :
    ∑ x,f x*g x=0 := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hg
  change (∑ x : Center p,(fun y : A=>value a.val y*value b y) x.val)=0
  rw [center_sum (p:=p) (fun y : A=>value a.val y*value b y)]
  exact normal_pairing_zero p hO a.val.1.toAddMonoidHom b.1.toAddMonoidHom a.val.2 b.2
    (fun x hx=>congrFun (LinearMap.mem_ker.mp a.property) ⟨x,hx⟩)

omit [Fintype A] in
private theorem center_one (p : A×Bit→Bit) : (1:Center p→Bit)∈CenterCode p := by
  refine ⟨(0,1),?_⟩
  funext i
  change ((0 : Module.Dual Bit A) i.val)+1=1
  simp

omit [Fintype A] in
private theorem normal_rank (p : A×Bit→Bit)
    (hFull : Function.Injective (evaluation p)) :
    Module.finrank Bit (CenterNormal p) =
      Module.finrank Bit ↥(LinearMap.ker (evaluation (odd p))) :=
  LinearMap.finrank_range_of_inj (normal_injective p (ProjectionBudget.faithful_of_spanning p hFull))

/-- At equal normal and center ranks, every pair of affine evaluations
on the doubled fibers is orthogonal. -/
theorem gram_zero (p : A×Bit→Bit) (hO : Orthogonal 3 p)
    (hFull : Function.Injective (evaluation p))
    (hR : affineRank (double p)≤Module.finrank Bit ↥(LinearMap.ker (evaluation (odd p)))) :
    ∀ (a b : Affine A), (∑ x : Center p,value a x.val*value b x.val)=0 := by
  have hEq : CenterNormal p=CenterCode p := by
    apply Submodule.eq_of_le_of_finrank_le code_normal
    rw [normal_rank p hFull]
    exact hR
  intro a b
  have ha : evaluation (double p) a∈CenterNormal p := hEq.symm ▸ ⟨a,rfl⟩
  exact orthogonal_normal p hO ha ⟨b,rfl⟩

/-- With odd center count and a one-dimensional gap, the even part
of the center code is the normal code, so its Gram form has rank one. -/
theorem gram_one (p : A×Bit→Bit) (hO : Orthogonal 3 p)
    (hFull : Function.Injective (evaluation p))
    (hR : affineRank (double p)≤Module.finrank Bit ↥(LinearMap.ker (evaluation (odd p)))+1)
    (hOdd : Fintype.card (Center p)%2=1) :
    ∀ (a b : Affine A), (∑ x : Center p,value a x.val*value b x.val)=
      (∑ x : Center p,value a x.val)*(∑ x : Center p,value b x.val) := by
  classical
  let E := CenterCode p
  let s := total.comp E.subtype
  have hC : total (1:Center p→Bit)=1 := by
    change (∑ _ : Center p,(1:Bit))=1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact (ZMod.natCast_eq_natCast_iff' _ 1 2).mpr hOdd
  have hS : Function.Surjective s := by
    intro b
    let x : E := ⟨1,center_one p⟩
    refine ⟨b • x,?_⟩
    rw [map_smul]
    change b • total (1:Center p→Bit)=b
    rw [hC,smul_eq_mul,mul_one]
  let P := LinearMap.range (E.subtype.comp (LinearMap.ker s).subtype)
  have hP (f : Center p→Bit) : f∈P ↔ f∈E ∧ total f=0 := by
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val.property,LinearMap.mem_ker.mp x.property⟩
    · rintro ⟨he,hf⟩
      exact ⟨⟨⟨f,he⟩,LinearMap.mem_ker.mpr hf⟩,rfl⟩
  have hSub : CenterNormal p≤P := by
    intro f hf
    refine (hP f).mpr ⟨code_normal hf,?_⟩
    have h := orthogonal_normal p hO hf (center_one p)
    simp only [Pi.one_apply,mul_one] at h
    exact h
  have hD := LinearMap.finrank_range_add_finrank_ker s
  rw [LinearMap.range_eq_top.mpr hS,finrank_top,Module.finrank_self] at hD
  have hDP : Module.finrank Bit P=Module.finrank Bit ↥(LinearMap.ker s) :=
    LinearMap.finrank_range_of_inj (Subtype.val_injective.comp Subtype.val_injective)
  have hEq : CenterNormal p=P := by
    apply Submodule.eq_of_le_of_finrank_le hSub
    rw [normal_rank p hFull,hDP]
    change Module.finrank Bit E≤_ at hR
    omega
  intro a b
  let f := evaluation (double p) a
  let g := evaluation (double p) b
  have hf : f∈E := ⟨a,rfl⟩
  have hg : g∈E := ⟨b,rfl⟩
  have hMem : f - total f • (1:Center p→Bit) ∈CenterNormal p := by
    rw [hEq,hP]
    refine ⟨E.sub_mem hf (E.smul_mem _ (center_one p)),?_⟩
    have H := total.toAddMonoidHom.map_sub f (total f • (1:Center p→Bit))
    change total (f-total f • (1:Center p→Bit)) =
      total f - total (total f • (1:Center p→Bit)) at H
    rw [H,map_smul,hC,smul_eq_mul,mul_one,sub_self]
  have hGram := orthogonal_normal p hO hMem hg
  change (∑ x, (f x-total f*1)*g x)=0 at hGram
  simp only [mul_one,sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum] at hGram
  exact sub_eq_zero.mp hGram

#print axioms gram_zero
#print axioms gram_one
end Zaremsky.CenterMoments
