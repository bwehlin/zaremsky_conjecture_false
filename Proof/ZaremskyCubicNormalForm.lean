import ZaremskyCubicCaseExclude
import ZaremskyCubicContractions

namespace Zaremsky.CubicNormalForm
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer

variable {W : Type*} [AddCommGroup W] [Fintype W]
variable {T : Type*} [AddCommGroup T] [Fintype T]

omit [Fintype W] [Fintype T] in
theorem maximal_pull (g : T → Bit) (b : T) {J : Type*} [AddCommGroup J]
    (e : W × J ≃+ T)
    (hM : ∀ (c : T) (K : AddSubgroup T), (∀ x : K, g (c+x.val) = 0) →
      Nat.card K ≤ Nat.card W) :
    CubicPlane.IsMaximalZero (fun x => g (b+e x)) := by
  intro D c hzero
  let a : D →+ T := e.toAddMonoidHom.comp D.subtype
  have a_inj : Function.Injective a := e.injective.comp Subtype.val_injective
  let A : D ≃ a.range := Equiv.ofBijective (fun x => ⟨a x,⟨x,rfl⟩⟩) ⟨
    fun _ _ eq => a_inj (congrArg (fun v : a.range => v.val) eq), by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩⟩
  rw [Nat.card_congr A]
  apply hM (b+e c) a.range
  rintro ⟨y,x,rfl⟩
  change g (b+e c+e x.val)=0
  rw [add_assoc,← map_add]
  exact hzero x

/-- The two-dimensional complement case of the cubic classification is independent
of the original frequency space and of the Fourier inequalities. -/
theorem normal_form_chart (g : T → Bit) (hg : degree 3 g)
    (hsize : 4*weight g < Fintype.card T)
    (b : T) {J : Type*} [AddCommGroup J] [Fintype J] (hJ : Fintype.card J = 4)
    (e : W × J ≃+ T) (n : Nat) (hn : Fintype.card W = 2^n)
    (hW : ∀ x : W, x+x=0) (hbin : ∀ y : J, y+y=0) (hz : ∀ x, g (b+e (x,0))=0)
    (hM : ∀ (c : T) (K : AddSubgroup T), (∀ x : K, g (c+x.val) = 0) →
      Nat.card K ≤ Nat.card W) :
    ∃ (E : W × (Bit × Bit) ≃+ T) (a b₁ c d : W →+ Bit) (A B C D l m r u : Bit),
       Function.Surjective (CubicIndependent.coords a b₁ c d) ∧
       ∀ x s t, g (b + E (x,(s,t))) =
       s*(A+a x+l*t)*(B+b₁ x+m*t)+t*(C+c x+r*s)*(D+d x+u*s) := by
  classical
  let f (u : W × J) := g (b+e u)
  have hf : degree 3 f := degree_affine_pull 3 hg e.toAddMonoidHom b
  have hm := maximal_pull g b e hM
  have hw₀ : weight f = weight g :=
    CubicCoordinates.weight_congr g (e.toEquiv.trans (Equiv.addLeft b))
  have hcard : Fintype.card W * Fintype.card J = Fintype.card T := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e.toEquiv
  have hw : 4 * weight f < Fintype.card W * Fintype.card J := by rwa [hw₀,hcard]
  have H := SliceSurplus.at_most_one n hn f hf hz (CubicPlane.slice_ne_zero hm hz hbin) hw
  let Min (j : J) : Prop := 4*weight (fun x : W => f (x,j)) = Fintype.card W
  have hExc : ∃ c : J, c ≠ 0 ∧ ¬ Min c := by
    by_cases hh : ∃ c : J, c≠0 ∧ ¬Min c
    · exact hh
    exfalso
    have Hmin (x : J) (hx : x≠0) : Min x := by
      by_contra hy
      exact hh ⟨x,hx,hy⟩
    obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [hJ])
    obtain ⟨P,_⟩ := CubicCaseExclude.axes hJ hbin j (by simpa using hj)
    apply CubicPlane.plane_contradicts hf hm hz hW P.toAddMonoidHom P.injective
    intro z hz'
    exact Hmin _ (fun h => hz' (P.injective (h.trans (map_zero P).symm)))
  obtain ⟨c,hc,hc'⟩ := hExc
  obtain ⟨P,hP⟩ := CubicCaseExclude.axes hJ hbin c hc
  let E : W × (Bit × Bit) ≃+ T :=
    (AddEquiv.prodCongr (AddEquiv.refl W) P).trans e
  let q (u : W × (Bit × Bit)) := g (b+E u)
  have hq : degree 3 q := degree_affine_pull 3 hg E.toAddMonoidHom b
  have hz' (x : W) : q (x,0) = 0 := by
    change g (b+e (x,P 0))=0
    rw [map_zero]
    exact hz x
  have hPq (s t : Bit) (h : s≠0 ∨ t≠0) (he : (s,t)≠(1,1)) :
      4*weight (fun x : W => q (x,(s,t))) = Fintype.card W := by
    change Min (P (s,t))
    have hu : (s,t) ≠ 0 := by
      rintro H
      have h1 : s=0 := congrArg Prod.fst H
      have h2 : t=0 := congrArg Prod.snd H
      exact h.elim (fun h => h h1) (fun h => h h2)
    refine (H.2 _ c (fun h => hu (P.injective (h.trans (map_zero P).symm))) hc ?_).resolve_right hc'
    exact fun h => he (P.injective (h.trans hP.symm))
  have hhi : 2*weight (fun x : W => q (x,(1,1))) < Fintype.card W := by
    change 2*weight (fun x : W => f (x,P (1,1))) < Fintype.card W
    rw [hP]
    exact H.1 c
  have hlo : Fintype.card W < 4*weight (fun x : W => q (x,(1,1))) := by
    let r (x : W) := f (x,c)
    have hr : degree 2 r := by
      have hv := slice_degree_two hf (AddMonoidHom.inl W J) 0
        (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hz x) (0,c)
      change degree 2 (fun x : W => f (0+(x,0)+(0,c))) at hv
      simpa only [zero_add,Prod.mk_add_mk,add_zero] using hv
    have hgr := (weight_gap n hn r hr (CubicPlane.slice_ne_zero hm hz hbin c hc)).resolve_left hc'
    have hnn : 0 < Fintype.card W := Fintype.card_pos
    change Fintype.card W < 4*weight (fun x : W => f (x,P (1,1)))
    rw [hP]
    change Fintype.card W < 4*weight r
    omega
  obtain ⟨a₁,b₁,c₁,d₁,A,B,C,D,l,m,r,u,hs,hN⟩ :=
    CubicComplete.normal_form n hn q hq hz' hW
      (hPq 1 0 (Or.inl (by decide)) (by decide))
      (hPq 0 1 (Or.inr (by decide)) (by decide)) hlo hhi
  exact ⟨E,a₁,b₁,c₁,d₁,A,B,C,D,l,m,r,u,hs,hN⟩

#print axioms normal_form_chart

open CubicContractions

def DisjointProducts (g : T → Bit) : Prop :=
  ∃ (a b c d e f : T →+ Bit) (A B C D E F : Bit),
    Function.Surjective ((coords a b c).prod (coords d e f)) ∧
    ∀ x, g x=(A+a x)*(B+b x)*(C+c x)+(D+d x)*(E+e x)*(F+f x)

omit [Fintype T] [Fintype W] in
theorem disjoint_of_form (g : T → Bit) (b₀ : T) (e : W × (Bit × Bit) ≃+ T)
    (a b c d : W →+ Bit) (A B C D l m r u : Bit)
    (hs : Function.Surjective (CubicIndependent.coords a b c d))
    (hg : ∀ x s t, g (b₀ + e (x,(s,t))) =
      s*(A+a x+l*t)*(B+b x+m*t)+t*(C+c x+r*s)*(D+d x+u*s)) :
    DisjointProducts g := by
  let L := CubicFlatExclude.six a b c d l m r u
  let M := L.comp e.symm.toAddMonoidHom
  let T₃ := CubicFlatExclude.Triple
  let M₁ := (AddMonoidHom.fst T₃ T₃).comp M
  let M₂ := (AddMonoidHom.snd T₃ T₃).comp M
  let p₁ := AddMonoidHom.fst Bit (Bit×Bit)
  let p₂ := (AddMonoidHom.fst Bit Bit).comp (AddMonoidHom.snd Bit (Bit×Bit))
  let p₃ := (AddMonoidHom.snd Bit Bit).comp (AddMonoidHom.snd Bit (Bit×Bit))
  let a₁ := p₁.comp M₁
  let a₂ := p₂.comp M₁
  let a₃ := p₃.comp M₁
  let b₁ := p₁.comp M₂
  let b₂ := p₂.comp M₂
  let b₃ := p₃.comp M₂
  refine ⟨a₁,a₂,a₃,b₁,b₂,b₃,a₁ b₀,A+a₂ b₀,B+a₃ b₀,b₁ b₀,C+b₂ b₀,D+b₃ b₀,?_,?_⟩
  · exact (CubicFlatExclude.six_surj a b c d l m r u hs).comp e.symm.surjective
  · intro v
    obtain ⟨⟨x,s,t⟩,hx⟩ := e.surjective (v-b₀)
    have hv : v=b₀+e (x,(s,t)) := by rw [hx,add_comm,sub_add_cancel]
    rw [hv,hg]
    have hM : M (e (x,(s,t))) = L (x,(s,t)) := by
      change L (e.symm (e (x,(s,t)))) = _
      rw [e.symm_apply_apply]
    have ha₁ : a₁ (e (x,(s,t)))=s := congrArg (fun q : T₃×T₃ => q.1.1) hM
    have ha₂ : a₂ (e (x,(s,t)))=a x+l*t := congrArg (fun q : T₃×T₃ => q.1.2.1) hM
    have ha₃ : a₃ (e (x,(s,t)))=b x+m*t := congrArg (fun q : T₃×T₃ => q.1.2.2) hM
    have hb₁ : b₁ (e (x,(s,t)))=t := congrArg (fun q : T₃×T₃ => q.2.1) hM
    have hb₂ : b₂ (e (x,(s,t)))=c x+r*s := congrArg (fun q : T₃×T₃ => q.2.2.1) hM
    have hb₃ : b₃ (e (x,(s,t)))=d x+u*s := congrArg (fun q : T₃×T₃ => q.2.2.2) hM
    simp only [map_add,ha₁,ha₂,ha₃,hb₁,hb₂,hb₃]
    have h₁ (a b : Bit) : a+(a+b)=b := by revert a b; decide
    have h₂ (a b c : Bit) : (a+b)+(b+c)=a+c := by revert a b c; decide
    simp only [h₁,h₂,← add_assoc]

theorem disjoint_chart (g : T → Bit) (hg : degree 3 g)
    (hsize : 4*weight g < Fintype.card T)
    (b : T) {J : Type*} [AddCommGroup J] [Fintype J] (hJ : Fintype.card J = 4)
    (e : W × J ≃+ T) (n : Nat) (hn : Fintype.card W = 2^n)
    (hW : ∀ x : W, x+x=0) (hbin : ∀ y : J, y+y=0) (hz : ∀ x, g (b+e (x,0))=0)
    (hM : ∀ (c : T) (K : AddSubgroup T), (∀ x : K, g (c+x.val) = 0) →
      Nat.card K ≤ Nat.card W) : DisjointProducts g := by
  obtain ⟨E,a,b₁,c,d,A,B,C,D,l,m,r,u,hs,hN⟩ := normal_form_chart g hg hsize b hJ e n hn hW hbin hz hM
  exact disjoint_of_form g b E a b₁ c d A B C D l m r u hs hN

#print axioms disjoint_chart

end Zaremsky.CubicNormalForm
