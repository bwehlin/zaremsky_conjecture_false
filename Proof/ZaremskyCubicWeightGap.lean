import ZaremskyCubicCoordinates
import ZaremskyCubicContractions

namespace Zaremsky.CubicWeightGap
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight

variable {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]

omit [Module Bit T] [Fintype T] in
private theorem maximal_pull {W J : Type*} [AddCommGroup W] [AddCommGroup J]
    (g : T → Bit) (b : T) (e : W×J ≃+ T)
    (hM : ∀ (c : T) (K : AddSubgroup T), (∀ x : K, g (c+x.val)=0) →
      Nat.card K≤Nat.card W) : CubicPlane.IsMaximalZero (fun x => g (b+e x)) := by
  intro D c hzero
  let a : D →+ T := e.toAddMonoidHom.comp D.subtype
  have ai : Function.Injective a := e.injective.comp Subtype.val_injective
  let A : D ≃ a.range := Equiv.ofBijective (fun x => ⟨a x,⟨x,rfl⟩⟩) ⟨
    fun _ _ e => ai (congrArg (fun v : a.range => v.val) e),by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩⟩
  rw [Nat.card_congr A]
  apply hM (b+e c) a.range
  rintro ⟨y,x,rfl⟩
  change g (b+e c+e x.val)=0
  rw [add_assoc,← map_add]
  exact hzero x

def Product (g : T → Bit) : Prop :=
  ∃ (a b c : T →+ Bit) (A B C : Bit),
    Function.Surjective (CubicContractions.coords a b c) ∧
    ∀ x, g x=(A+a x)*(B+b x)*(C+c x)

/-- A nonzero cubic is either minimum weight (one eighth of the
binary space) or at least three halves of that weight. The proof
only needs the quadratic gap and the maximal zero flat. -/
theorem gap_form (g : T → Bit) (hg : degree 3 g) (hp : 0<weight g) :
    (8*weight g=Fintype.card T ∧ Product g) ∨ 3*Fintype.card T≤16*weight g := by
  classical
  by_cases hs : 4*weight g<Fintype.card T
  · have hz : ∃ x, g x=0 := by
      by_contra! h
      have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
      have h1 (x : T) : g x=1 := (hb _).resolve_left (h x)
      have he : weight g=Fintype.card T := by simp [weight,h1]
      omega
    obtain ⟨b,H,J,hHJ,hB,hcard,hMax⟩ := CubicCoordinates.maximal_complement_small g hg hz hs
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    let : Fintype H := Fintype.ofFinite _
    let : Fintype J := Fintype.ofFinite _
    let e := H.prodEquivOfIsCompl J hHJ
    let f (x : H×J) := g (b+e x)
    let m := Fintype.card H
    let a (y : J) := weight (fun x : H => f (x,y))
    have hCard : m*Fintype.card J=Fintype.card T := by
      have h := Fintype.card_congr e.toEquiv
      rwa [Fintype.card_prod] at h
    have hw : weight f=weight g := CubicCoordinates.weight_congr g (e.toEquiv.trans (Equiv.addLeft b))
    have hSum : (∑ y : J,a y)=weight g := (SliceSurplus.weight_sum f).symm.trans hw
    have hBase (x : H) : f (x,0)=0 := by
      change g (b+e (x,0))=0
      rw [Submodule.coe_prodEquivOfIsCompl']
      simpa using hB x
    have hZero : a 0=0 := by simp [a,weight,hBase,show (0:Bit)≠1 by decide]
    have hMax' := maximal_pull g b e.toAddEquiv hMax
    have hδ : degree 3 f := degree_affine_pull 3 hg e.toAddEquiv.toAddMonoidHom b
    have hBin (x : J) : x+x=0 := by
      have H := add_smul (1:Bit) 1 x
      rw [show (1:Bit)+1=0 by decide,zero_smul,one_smul] at H
      exact H.symm
    have hH : m=2^(Module.finrank Bit H) := by
      simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := H))
    have hJ : Fintype.card J=2^(Module.finrank Bit J) := by
      simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := J))
    have hcard' : Fintype.card J≤4 := by rwa [← Nat.card_eq_fintype_card]
    have hFin : Module.finrank Bit J≤2 := by
      by_contra! H
      have he : 2^3≤(2:Nat)^(Module.finrank Bit J) :=
        pow_le_pow_right₀ (by decide) (by omega)
      rw [← hJ] at he
      omega
    have each (y : J) (hy : y≠0) : 4*a y=m ∨ 3*m≤8*a y := by
      have hq := slice_degree_two hδ (AddMonoidHom.inl H J) 0
        (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hBase x) (0,y)
      change degree 2 (fun x : H => f (0+(x,0)+(0,y))) at hq
      have hd : degree 2 (fun x : H => f (x,y)) := by
        simpa only [zero_add,Prod.mk_add_mk,add_zero] using hq
      exact weight_gap _ hH _ hd (CubicPlane.slice_ne_zero hMax' hBase hBin y hy)
    have hjc : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
      have h : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
      rcases h with h|h|h <;> rw [hJ,h] <;> decide
    rcases hjc with h|h|h
    · have huniv : (Finset.univ : Finset J) = {0} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_univ _))
        simp [h]
      rw [huniv,Finset.sum_singleton,hZero] at hSum
      omega
    · obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [h])
      have hj' : j≠0 := by simpa using hj
      have huniv : (Finset.univ : Finset J) = {0,j} := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        rw [Finset.card_univ,h,Finset.card_pair (Ne.symm hj')]
      rw [huniv,Finset.sum_insert (by simpa using Ne.symm hj'),Finset.sum_singleton,hZero,zero_add] at hSum
      have hh := each j hj'
      rw [h] at hCard
      rcases hh with hmin | hgap
      · left
        refine ⟨by omega,?_⟩
        have hq := slice_degree_two hδ (AddMonoidHom.inl H J) 0
          (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hBase x) (0,j)
        change degree 2 (fun x : H => f (0+(x,0)+(0,j))) at hq
        have hd : degree 2 (fun x : H => f (x,j)) := by
          simpa only [zero_add,Prod.mk_add_mk,add_zero] using hq
        have hBinH (x : H) : x+x=0 := by
          have H := add_smul (1:Bit) 1 x
          rw [show (1:Bit)+1=0 by decide,zero_smul,one_smul] at H
          exact H.symm
        obtain ⟨a₀,b₀,A₀,B₀,hab,heval⟩ :=
          CubicTwoFlat.min_two_factors _ hd hBinH hmin
        have hCases (y : J) : y=0 ∨ y=j := by
          have H := Finset.mem_univ y
          rw [huniv] at H
          simpa only [Finset.mem_insert,Finset.mem_singleton] using H
        let selJ : J →+ Bit :=
          { toFun := fun y => if y=0 then 0 else 1
            map_zero' := ite_eq_left rfl
            map_add' := by
              intro y z
              rcases hCases y with hy|hy <;> rcases hCases z with hz|hz <;>
                rw [hy,hz] <;> simp [hj',hBin j,show (1:Bit)+1=0 by decide] }
        let E := e.symm.toAddEquiv.toAddMonoidHom
        let a : T →+ Bit := a₀.comp ((AddMonoidHom.fst H J).comp E)
        let c : T →+ Bit := selJ.comp ((AddMonoidHom.snd H J).comp E)
        let bh : T →+ Bit := b₀.comp ((AddMonoidHom.fst H J).comp E)
        have hE (x : H) (y : J) : E (e (x,y))=(x,y) := e.symm_apply_apply _
        have hsel : selJ j=1 := ite_eq_right hj'
        refine ⟨a,bh,c,A₀+a b,B₀+bh b,c b,?_,?_⟩
        · rintro ⟨p,q,r⟩
          obtain ⟨x,hx⟩ := hab (p,q)
          have hxa := congrArg Prod.fst hx
          have hxb := congrArg Prod.snd hx
          have hr (r : Bit) : r=0 ∨ r=1 := by revert r; decide
          rcases hr r with h0|h0
          · refine ⟨e (x,0),?_⟩
            change (a₀ (E (e (x,0))).1,b₀ (E (e (x,0))).1, selJ (E (e (x,0))).2)=(p,q,r)
            rw [hE,h0,map_zero]
            exact Prod.ext hxa (Prod.ext hxb rfl)
          · refine ⟨e (x,j),?_⟩
            change (a₀ (E (e (x,j))).1,b₀ (E (e (x,j))).1, selJ (E (e (x,j))).2)=(p,q,r)
            rw [hE,h0]
            exact Prod.ext hxa (Prod.ext hxb hsel)
        · intro y
          obtain ⟨⟨x,z⟩,hy⟩ := e.surjective (y-b)
          have hy' : y=b+e (x,z) := by rw [hy,add_comm,sub_add_cancel]
          rw [hy']
          have ha : a (e (x,z))=a₀ x := by change a₀ (E (e (x,z))).1=_; rw [hE]
          have hb : bh (e (x,z))=b₀ x := by change b₀ (E (e (x,z))).1=_; rw [hE]
          have hc : c (e (x,z))=selJ z := by change selJ (E (e (x,z))).2=_; rw [hE]
          simp only [map_add,ha,hb,hc]
          have hh (a b c : Bit) : (a+b)+(b+c)=a+c := by revert a b c; decide
          have hh' (a b : Bit) : a+(a+b)=b := by revert a b; decide
          rw [hh,hh,hh']
          change f (x,z)=(A₀+a₀ x)*(B₀+b₀ x)*selJ z
          rcases hCases z with rfl|rfl
          · rw [hBase,map_zero,mul_zero]
          · rw [hsel,mul_one,heval]
      · right; omega
    · let P : Finset J := Finset.univ.erase 0
      have hP : P.card=3 := by simp [P,Finset.card_erase_of_mem (Finset.mem_univ (0:J)),h]
      have he := Finset.sum_erase_add (Finset.univ : Finset J) a (Finset.mem_univ (0:J))
      rw [hZero,add_zero,hSum] at he
      change (∑ y ∈ P,a y)=weight g at he
      have hstep (y : J) (hy : y∈P) : m≤4*a y := by
        have hh := each y (Finset.mem_erase.mp hy).1
        omega
      have hh := Finset.sum_le_sum (s := P) hstep
      simp only [Finset.sum_const,nsmul_eq_mul,hP,← Finset.mul_sum,he] at hh
      rw [h] at hCard
      right; omega
  · right; omega

theorem gap (g : T → Bit) (hg : degree 3 g) (hp : 0<weight g) :
    8*weight g=Fintype.card T ∨ 3*Fintype.card T≤16*weight g :=
  (gap_form g hg hp).elim (fun h => Or.inl h.1) Or.inr

#print axioms gap_form
#print axioms gap
end Zaremsky.CubicWeightGap
