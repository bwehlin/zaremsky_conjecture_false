import ZaremskyProjectionSplitting

namespace Zaremsky.BinaryDegreeDuality
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.CubicOrthogonal
open Zaremsky.CubicNormalForm Zaremsky.VolumeForms

variable {A : Type*} [AddCommGroup A] [Module Bit A] [Fintype A]

private def cubeSplit (d : Nat) : (Cube d × Bit) ≃ₗ[Bit] Cube (d+1) :=
  (LinearEquiv.prodComm Bit (Cube d) Bit).trans (Fin.consLinearEquiv Bit (fun _ : Fin (d+1)=>Bit))

private theorem sum_bit (g : Bit→Bit) : (∑ b,g b)=g 0+g 1 := by
  classical
  have h : (Finset.univ : Finset Bit)={0,1} := by
    ext b
    exact (by decide : ∀ b : Bit,b∈Finset.univ ↔ b∈({0,1}:Finset Bit)) b
  rw [h,Finset.sum_insert (by decide),Finset.sum_singleton]

omit [AddCommGroup A] [Module Bit A] in
private theorem binary_product_sum (f : A×Bit→Bit) :
    (∑ x,f x)=∑ x : A,(f (x,0)+f (x,1)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun x _=>sum_bit (fun b=>f (x,b)))

omit [Fintype A] in
private theorem pull_degree {B : Type*} [AddCommGroup B] [Module Bit B]
    (e : B→ₗ[Bit] A) {f : A→Bit} (n : Nat) (h : degree n f) : degree n (f ∘ e) := by
  have H := degree_affine_pull n h e.toAddMonoidHom 0
  simp only [zero_add] at H ⊢
  exact H

omit [Fintype A] in
private theorem push_degree {B : Type*} [AddCommGroup B] [Module Bit B]
    (e : B≃ₗ[Bit] A) {f : A→Bit} (n : Nat) (h : degree n (f ∘ e)) : degree n f := by
  have H := pull_degree e.symm.toLinearMap n h
  have he : (f ∘ e) ∘ e.symm.toLinearMap = f := by
    funext x
    exact congrArg f (e.apply_symm_apply x)
  rwa [he] at H

private def diff (r : A×Bit→Bit) (x : A) := r (x,0)+r (x,1)
private def upper (r : A×Bit→Bit) (x : A) := r (x,1)

private theorem odd_orth (r : A×Bit→Bit) (n : Nat) (hr : Orthogonal n r) :
    Orthogonal n (diff r) := by
  intro f hf
  have H := hr (f ∘ LinearMap.fst Bit A Bit) (pull_degree (LinearMap.fst Bit A Bit) n hf)
  rw [binary_product_sum] at H
  simp only [diff,add_mul] at H ⊢
  exact H

private theorem upper_orth (r : A×Bit→Bit) (n : Nat) (hr : Orthogonal (n+1) r) :
    Orthogonal n (upper r) := by
  intro f hf
  have H := hr (fun x=>x.2 * f x.1)
    (degree_mul_linear n (pull_degree (LinearMap.fst Bit A Bit) n hf)
      (LinearMap.snd Bit A Bit).toAddMonoidHom)
  rw [binary_product_sum] at H
  simpa only [upper,zero_mul,mul_zero,one_mul,zero_add] using H

omit [AddCommGroup A] [Module Bit A] [Fintype A] in
private theorem rec_formula (r : A×Bit→Bit) :
    r = fun x => upper r x.1 + (x.2+1)*diff r x.1 := by
  funext x
  have he : ∀ b c d : Bit, (if b=0 then c else d)=d+(b+1)*(c+d) := by decide
  rcases x with ⟨x,b⟩
  have hs : ∀ b : Bit,b=0 ∨ b=1 := by decide
  rcases hs b with rfl|rfl
  · simpa only [ite_eq_left rfl,↓reduceIte,upper,diff] using he 0 (r (x,0)) (r (x,1))
  · simpa only [ite_eq_right (by decide : (1:Bit)≠0),upper,diff] using he 1 (r (x,0)) (r (x,1))

omit [Fintype A] in
private theorem rec_degree (r : A×Bit→Bit) (n : Nat)
    (hu : degree (n+1) (upper r)) (hd : degree n (diff r)) :
    degree (n+1) r := by
  have H := degree_add _ (pull_degree (LinearMap.fst Bit A Bit) _ hu)
    (degree_mul_affine _ (pull_degree (LinearMap.fst Bit A Bit) _ hd)
      (LinearMap.snd Bit A Bit).toAddMonoidHom 1)
  exact (rec_formula r).symm ▸ H

omit [Fintype A] in
private theorem stable (r : A×Bit→Bit) (n : Nat)
    (hu : degree n (upper r)) (hd : diff r=0) : degree n r := by
  have h : r=(upper r) ∘ LinearMap.fst Bit A Bit := by
    funext x
    have H := congrFun (rec_formula r) x
    rw [hd] at H
    simp only [Pi.zero_apply,mul_zero,add_zero] at H ⊢
    exact H
  rw [h]
  exact pull_degree _ _ hu

private theorem cube_any (d : Nat) (r : Cube d→Bit) : degree d r := by
  induction d with
  | zero => exact fun x y=>congrArg r (Subsingleton.elim x y)
  | succ d ih =>
    apply push_degree (cubeSplit d)
    exact rec_degree _ d (degree_weak d (ih _)) (ih _)

/-- A mask orthogonal to all tests of degree n has complementary
Reed–Muller degree, or vanishes if the test degree fills the dimension. -/
theorem cube_dual (d n : Nat) (r : Cube d→Bit) (hr : Orthogonal n r) :
    (n<d → degree (d-1-n) r) ∧ (d≤n → r=0) := by
  classical
  induction d generalizing n with
  | zero =>
    refine ⟨fun h=>False.elim (Nat.not_lt_zero _ h),fun _=>?_⟩
    funext x
    have H := hr (fun _=>1) (degree_const n 1)
    simp only [mul_one,Fintype.sum_unique] at H
    change r x=0
    exact (congrArg r (Subsingleton.elim x _)).trans H
  | succ d ih =>
    let e := cubeSplit d
    let R := r ∘ e
    have hR : Orthogonal n R := OrthogonalCharts.restrict n r hr 0 e.toLinearMap e.injective
      (fun x _=>⟨e.symm x,by simp [e]⟩) |> fun h => by simp only [zero_add] at h; exact h
    obtain ⟨hD,hDzero⟩ := ih n (diff R) (odd_orth R n hR)
    refine ⟨fun hn=>?_,fun hn=>?_⟩
    · apply push_degree e
      change degree (d-n) R
      have hu : degree (d-n) (upper R) := by
        cases n with
        | zero => exact cube_any d _
        | succ n =>
          have H := (ih n (upper R) (upper_orth R n hR)).1 (by omega)
          rwa [show d-1-n=d-(n+1) by omega] at H
      by_cases h : n<d
      · have hd := hD h
        have H : d-n=(d-1-n)+1 := by omega
        rw [H] at hu ⊢
        exact rec_degree _ _ hu hd
      · exact stable _ _ hu (hDzero (by omega))
    · have hz : upper R=0 := by
        cases n with
        | zero => omega
        | succ n => exact (ih n _ (upper_orth R n hR)).2 (by omega)
      have hd := hDzero (by omega)
      have H : R=0 := by
        rw [rec_formula R,hz,hd]
        rfl
      funext x
      have Hx := congrFun H (e.symm x)
      simpa only [R,Function.comp_apply,LinearEquiv.apply_symm_apply,Pi.zero_apply] using Hx

theorem dual (r : A→Bit) (n : Nat) (hr : Orthogonal n r) :
    let m := Module.finrank Bit A
    (n<m → degree (m-1-n) r) ∧ (m≤n → r=0) := by
  classical
  let m := Module.finrank Bit A
  let e : Cube m ≃ₗ[Bit] A := (Module.finBasis Bit A).equivFun.symm
  let R := r ∘ e
  have hR : Orthogonal n R := by
    have H := OrthogonalCharts.restrict n r hr 0 e.toLinearMap e.injective
      (fun x _=>⟨e.symm x,by simp⟩)
    simp only [zero_add] at H
    exact H
  have ⟨hd,hz⟩ := cube_dual m n R hR
  refine ⟨fun h=>push_degree e _ (hd h),fun h=>?_⟩
  funext a
  have h' := congrFun (hz h) (e.symm a)
  change r (e (e.symm a))=0 at h'
  rwa [e.apply_symm_apply] at h'

def Products (T : Type*) [AddCommGroup T] [Module Bit T] : Set (T→Bit) :=
  {f | ∃ (l k : T→ₗ[Bit] Bit) (c d : Bit), f=fun x => (l x+c)*(k x+d)}

def quadraticTests (T : Type*) [AddCommGroup T] [Module Bit T] : Submodule Bit (T→Bit) :=
  Submodule.span Bit (Products T)

omit [Fintype A] in
private theorem test_pull {B : Type*} [AddCommGroup B] [Module Bit B]
    (e : B→ₗ[Bit] A) {f : A→Bit} (h : f∈quadraticTests A) :
    f ∘ e∈quadraticTests B := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · rintro f ⟨a,b,c,d,rfl⟩
    exact Submodule.subset_span ⟨a.comp e,b.comp e,c,d,rfl⟩
  · exact (quadraticTests B).zero_mem
  · intro f g _ _ hf hg
    exact (quadraticTests B).add_mem hf hg
  · intro c f _ hf
    exact (quadraticTests B).smul_mem c hf

omit [Fintype A] in
private theorem affine_of_one (f : A→Bit) (h : degree 1 f) :
    ∃ (l : A→ₗ[Bit] Bit) (c : Bit),∀ x,f x=l x+c := by
  obtain ⟨u,hu⟩ := derivative_additive_of_degree_one h 0
  refine ⟨VolumeRankOne.linear u,f 0,fun x=>?_⟩
  change f x=u x+f 0
  rw [hu,d,zero_add,add_assoc,binary_add_self,add_zero]

private theorem test_span_cube (d : Nat) (f : Cube d→Bit) (h : degree 2 f) :
    f∈quadraticTests (Cube d) := by
  induction d with
  | zero =>
    apply Submodule.subset_span
    refine ⟨0,0,f default,1,?_⟩
    funext x
    simp only [LinearMap.zero_apply,zero_add,mul_one]
    exact congrArg f (Subsingleton.elim x default)
  | succ d ih =>
    let e := cubeSplit d
    let r := f ∘ e
    have hr : degree 2 r := pull_degree e.toLinearMap 2 h
    have hu : degree 2 (upper r) := by
      let f0 : Cube d→+ (Cube d×Bit) := (LinearMap.inl Bit (Cube d) Bit).toAddMonoidHom
      have H := degree_affine_pull 2 hr f0 (0,1)
      simp only [show ∀ x : Cube d,(0,1)+f0 x=(x,1) from fun x=>Prod.ext (zero_add x) (add_zero 1)] at H
      exact H
    have hd : degree 1 (diff r) := by
      let f0 : Cube d→+ (Cube d×Bit) := (LinearMap.inl Bit (Cube d) Bit).toAddMonoidHom
      have H := degree_affine_pull 1 (hr (0,1)) f0 0
      have he (x : Cube d) : CubicSlices.d (0,1) r (0+f0 x)=diff r x := by
        change r ((0+(x,0))+(0,1))+r (0+(x,0))=_
        rw [zero_add,show ((x,0)+(0,1):Cube d×Bit)=(x,1) from Prod.ext (add_zero x) (zero_add 1)]
        exact add_comm _ _
      simpa only [he] using H
    obtain ⟨l,c,hl⟩ := affine_of_one (diff r) hd
    have hR : r∈quadraticTests (Cube d×Bit) := by
      have hFirst := test_pull (LinearMap.fst Bit (Cube d) Bit) (ih _ hu)
      have hSecond : (fun x : Cube d×Bit=>(x.2+1)*diff r x.1)∈quadraticTests (Cube d×Bit) := by
        apply Submodule.subset_span
        exact ⟨LinearMap.snd Bit (Cube d) Bit,l.comp (LinearMap.fst Bit (Cube d) Bit),1,c,
          funext (fun x=>by rw [hl]; rfl)⟩
      exact (rec_formula r).symm ▸ (quadraticTests _).add_mem hFirst hSecond
    have H := test_pull e.symm.toLinearMap hR
    have he : r ∘ e.symm.toLinearMap=f := funext (fun x=>congrArg f (e.apply_symm_apply x))
    rwa [he] at H

/-- Every quadratic test is in the span of products of affine forms. -/
theorem test_span (f : A→Bit) (h : degree 2 f) : f∈quadraticTests A := by
  classical
  let n := Module.finrank Bit A
  let e : Cube n ≃ₗ[Bit] A := (Module.finBasis Bit A).equivFun.symm
  have H := test_pull e.symm.toLinearMap (test_span_cube n _ (pull_degree e.toLinearMap 2 h))
  have he : (f ∘ e.toLinearMap) ∘ e.symm.toLinearMap=f := funext (fun x=>congrArg f (e.apply_symm_apply x))
  rwa [he] at H

theorem quadratic_of_moments (r : A→Bit)
    (h : ∀ (l k : A→ₗ[Bit] Bit) (c d : Bit), ∑ x,r x*((l x+c)*(k x+d))=0) :
    Orthogonal 2 r := by
  intro f hf
  have H := test_span f hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ H
  · rintro f ⟨l,k,c,d,rfl⟩
    exact h l k c d
  · simp
  · intro f g _ _ hF hG
    simp [mul_add,Finset.sum_add_distrib,hF,hG]
  · intro c f _ hF
    have he (x : A) : r x*(c*f x)=c*(r x*f x) := by ring
    change (∑ x,r x*(c*f x))=0
    simp only [he,←Finset.mul_sum,hF,mul_zero]

#print axioms cube_dual
#print axioms dual
#print axioms quadratic_of_moments
end Zaremsky.BinaryDegreeDuality
