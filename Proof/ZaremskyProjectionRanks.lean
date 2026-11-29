import ZaremskyOddProjection

namespace Zaremsky.ProjectionRanks
open scoped BigOperators
open Zaremsky.CubicOrthogonal Zaremsky.AffineBaseline Zaremsky.OddProjection

variable {A : Type*} [Fintype A] [AddCommGroup A] [Module Bit A]

abbrev Affine (A : Type*) [AddCommGroup A] [Module Bit A] := Module.Dual Bit A × Bit

def value (f : Affine A) (x : A) : Bit := f.1 x+f.2

def evaluation (pred : A→Bit) : Affine A→ₗ[Bit] ({a // pred a=1}→Bit) where
  toFun f a := value f a.val
  map_add' f g := by funext i; simp [value,add_add_add_comm]
  map_smul' c f := by funext i; simp [value,mul_add,smul_eq_mul]

private def dotB {I : Type*} [Fintype I] :
    (I→Bit) →ₗ[Bit] Module.Dual Bit (I→Bit) where
  toFun x :=
    { toFun := fun y => ∑ i,x i*y i
      map_add' := fun y z => by simp [mul_add,Finset.sum_add_distrib]
      map_smul' := fun a y => by
        simp [smul_eq_mul,Finset.mul_sum,mul_left_comm] }
  map_add' x y := by ext z; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by ext z; simp [smul_eq_mul,Finset.mul_sum,mul_assoc]

private theorem dotB_apply {I : Type*} [Fintype I] (x y : I→Bit) :
    dotB x y=∑ i,x i*y i := rfl

private theorem dotB_injective {I : Type*} [Fintype I] :
    Function.Injective (dotB (I:=I)) := by
  classical
  intro f g hfg
  funext i
  have h := congrFun (congrArg DFunLike.coe hfg) (Pi.single i 1)
  rw [dotB_apply,dotB_apply] at h
  simpa [Pi.single_apply,mul_ite] using h

omit [AddCommGroup A] [Module Bit A] in
private theorem sum_double (r : A×Bit→Bit) (h : A→Bit) :
    (∑ x : {a // double r a=1}, h x.val)=∑ x : A,double r x*h x := by
  classical
  rw [←Finset.sum_subtype (Finset.univ.filter (fun x=>double r x=1))]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have hb : ∀ z : Bit,z=0 ∨ z=1 := by decide
    rcases hb (double r x) with h'|h' <;> simp [h']
  · intro a
    simp

/-- A nonzero normal word on the paired centers has weight at least
four, since its support is orthogonal to all affine tests. -/
theorem normal_minimum (r : A×Bit→Bit) (hr : Orthogonal 3 r) (f : Affine A)
    (hf : ∀ x, odd r x=1 → value f x=0)
    (hn : evaluation (double r) f≠0) :
    4≤QuadraticWeight.weight (evaluation (double r) f) := by
  classical
  let q (x : A) := double r x * value f x
  let S := Finset.univ.filter (fun x=>q x=1)
  have hS : S.Nonempty := by
    have hex : ∃ i : {a // double r a=1}, value f i.val≠0 := by
      by_contra! h
      apply hn
      funext i
      exact h i
    obtain ⟨i,hi⟩ := hex
    have hbit : ∀ z : Bit,z=0 ∨ z=1 := by decide
    have hc : value f i.val=1 := (hbit _).resolve_left hi
    exact ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [q,i.property,hc]⟩⟩
  have hO : ShortTrade.AffineOrth S := by
    intro g c
    have H := normal_pairing_zero r hr f.1.toAddMonoidHom g.toAddMonoidHom f.2 c hf
    have H' : (∑ x : A, q x*(c+g x))=0 := by
      simpa only [q,value,mul_assoc,add_comm c,LinearMap.toAddMonoidHom_coe] using H
    have he (x : A) : q x*(c+g x)=if q x=1 then c+g x else 0 := by
      have hbit : ∀ z : Bit,z=0 ∨ z=1 := by decide
      rcases hbit (q x) with h|h <;> simp [h]
    simp only [he,←Finset.sum_filter] at H'
    exact H'
  have hcount : S.card=QuadraticWeight.weight (evaluation (double r) f) := by
    let U := (Finset.univ.filter (fun i : {a // double r a=1}=>value f i.val=1))
    have hh : U.map ⟨Subtype.val,Subtype.val_injective⟩=S := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          simp [q,i.property,(Finset.mem_filter.mp hi).2]⟩
      · intro hx
        have h : double r x*value f x=1 := (Finset.mem_filter.mp hx).2
        have hb : ∀ a b : Bit,a*b=1 → a=1 ∧ b=1 := by decide
        obtain ⟨h₁,h₂⟩ := hb _ _ h
        exact Finset.mem_map.mpr ⟨⟨x,h₁⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩,rfl⟩
    rw [←hh,Finset.card_map]
    rfl
  rw [←hcount]
  exact ShortTrade.affine_minimum S hO hS

omit [Fintype A] in
theorem normal_injective (r : A×Bit→Bit)
    (hFaithful : ∀ f : Affine A, (∀ x, odd r x=1 → value f x=0) →
      (∀ x, double r x=1 → value f x=0) → f=0) :
    Function.Injective ((evaluation (double r)).comp (LinearMap.ker (evaluation (odd r))).subtype) := by
  let N : Submodule Bit (Affine A) := LinearMap.ker (evaluation (odd r))
  let T := (evaluation (double r)).comp N.subtype
  change Function.Injective T
  intro f g hfg
  apply sub_eq_zero.mp
  let e := f-g
  apply Subtype.ext
  change e.val=0
  apply hFaithful e.val
  · intro x hx
    exact congrFun (LinearMap.mem_ker.mp e.property) ⟨x,hx⟩
  · intro x hx
    have he : T e=0 := by change T (f-g)=0; exact (T.toAddMonoidHom.map_sub f g).trans (sub_eq_zero.mpr hfg)
    exact congrFun he ⟨x,hx⟩

/-- A doubled-fiber normal code of rank v consumes at least v
additional dimensions beside the affine-evaluation space of the
centers. In particular its length is at least 2v. -/
theorem rank_bounds (r : A×Bit→Bit) (hr : Orthogonal 3 r)
    (hFaithful : ∀ f : Affine A, (∀ x, odd r x=1 → value f x=0) →
      (∀ x, double r x=1 → value f x=0) → f=0) :
    let v := Module.finrank Bit ↥(LinearMap.ker (evaluation (odd r)))
    let j := Fintype.card {a // double r a=1}
    v+Module.finrank Bit ↥(LinearMap.range (evaluation (double r)))≤j ∧
      2*v≤j ∧
      Module.finrank Bit ↥(LinearMap.range (evaluation (odd r)))+v=Module.finrank Bit A+1 := by
  classical
  let I := {a // double r a=1}
  let N : Submodule Bit (Affine A) := LinearMap.ker (evaluation (odd r))
  let Q : Submodule Bit (I→Bit) := LinearMap.range (evaluation (double r))
  let T := (evaluation (double r)).comp N.subtype
  have hInject := normal_injective r hFaithful
  have hn : Module.finrank Bit ↥(LinearMap.range T)=Module.finrank Bit N := by
    rw [←LinearMap.finrank_range_of_inj hInject]
  have hSub : LinearMap.range T≤Q := by
    rintro _ ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  let U := dotB.comp T
  have hOrth : LinearMap.range U≤Q.dualAnnihilator := by
    rintro _ ⟨f,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro g hg
    obtain ⟨g,rfl⟩ := hg
    change dotB (evaluation (double r) f.val) (evaluation (double r) g)=0
    rw [dotB_apply]
    change (∑ i : I, (fun x : A => value f.val x*value g x) i.val)=0
    rw [sum_double r (fun x => value f.val x*value g x)]
    have hz (x : A) (hx : odd r x=1) : value f.val x=0 :=
      congrFun (LinearMap.mem_ker.mp f.property) ⟨x,hx⟩
    exact normal_pairing_zero r hr f.val.1.toAddMonoidHom g.1.toAddMonoidHom f.val.2 g.2 hz
  have ho := Submodule.finrank_mono hOrth
  have hq := Submodule.finrank_mono hSub
  have hqDim : Module.finrank Bit (I→Bit)=Fintype.card I := Module.finrank_fintype_fun_eq_card Bit
  have hu := LinearMap.finrank_range_of_inj (f:=U) (dotB_injective.comp hInject)
  rw [hu] at ho
  rw [hn] at hq
  have hQ := Subspace.finrank_add_finrank_dualAnnihilator_eq Q
  rw [hqDim] at hQ
  have hRank := LinearMap.finrank_range_add_finrank_ker (evaluation (odd r))
  rw [Module.finrank_prod,Subspace.dual_finrank_eq] at hRank
  have hb : Module.finrank Bit Bit=1 := Module.finrank_self Bit
  rw [hb] at hRank
  change Module.finrank Bit N+Module.finrank Bit Q≤Fintype.card I ∧
    2*Module.finrank Bit N≤Fintype.card I ∧
    Module.finrank Bit ↥(LinearMap.range (evaluation (odd r)))+Module.finrank Bit N=Module.finrank Bit A+1
  change Module.finrank Bit N≤Module.finrank Bit Q.dualAnnihilator at ho
  change Module.finrank Bit N≤Module.finrank Bit Q at hq
  change Module.finrank Bit Q+Module.finrank Bit Q.dualAnnihilator=Fintype.card I at hQ
  exact ⟨by omega,by omega,hRank⟩

#print axioms normal_minimum
#print axioms rank_bounds
end Zaremsky.ProjectionRanks
