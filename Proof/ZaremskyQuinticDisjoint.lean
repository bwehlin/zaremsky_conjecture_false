import ZaremskyQuinticCaseSplit
import ZaremskyQuarticUniqueness

namespace Zaremsky.QuinticDisjoint
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight Zaremsky.VolumeForms
open Zaremsky.LeadingForms Zaremsky.TopDerivatives Zaremsky.QuinticFlatObstructions
open Zaremsky.QuarticTwoFlats Zaremsky.QuinticCaseSplit
set_option maxHeartbeats 1000000
theorem normalize {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]
    (g : T → Bit) (h : QuarticWeightGap.Product g) :
    ∃ (L : T →+ Cube 4) (A : Cube 4), Function.Surjective L ∧
      ∀ x, g x = affineProduct A (L x) := by
  obtain ⟨a,b,c,d,A,B,C,D,hs,h⟩ := h
  let L : T →+ Cube 4 :=
    { toFun := fun x => ![a x,b x,c x,d x]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := by intro x y; ext i; fin_cases i <;> simp }
  refine ⟨L,![A,B,C,D],?_,?_⟩
  · intro v
    obtain ⟨x,hx⟩ := hs (v 0,v 1,v 2,v 3)
    refine ⟨x,funext (fun i => ?_)⟩
    have h₀ := congrArg Prod.fst hx
    have h₁ := congrArg (fun p : Bit×CubicContractions.Trip => p.2.1) hx
    have h₂ := congrArg (fun p : Bit×CubicContractions.Trip => p.2.2.1) hx
    have h₃ := congrArg (fun p : Bit×CubicContractions.Trip => p.2.2.2) hx
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · intro x
    rw [h,affineProduct]
    simp [L,Fin.prod_univ_succ,mul_assoc]

private def quadEquiv : Quadruple ≃+ Cube 4 where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv x := by rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

theorem product_indicator (a x : Cube 4) :
    affineProduct a x=(if x=(fun i => 1-a i) then 1 else 0) := by
  have h₁ : affineProduct a x=1 ↔ x=(fun i => 1-a i) := by
    constructor
    · intro h
      have H := affineProduct_one a x h
      exact H
    · intro h
      rw [h,affineProduct]
      have h (i : Fin 4) : a i+(1-a i)=1 := by ring
      simp only [h,Finset.prod_const_one]
  by_cases he : x=(fun i => 1-a i)
  · rw [ite_eq_left he,h₁.mpr he]
  · rw [ite_eq_right he]
    have hh := (show ∀ z : Bit,z=0 ∨ z=1 by decide) (affineProduct a x)
    exact hh.resolve_right (fun h => he (h₁.mp h))

private theorem equal_fibers {W : Type*} [AddCommGroup W] (A B : W →+ Cube 4)
    (h : A.ker=B.ker) (x y : W) : (A x=A y) ↔ (B x=B y) := by
  have hA : x-y∈A.ker ↔ A x=A y := by change A (x-y)=0 ↔ _; rw [map_sub,sub_eq_zero]
  have hB : x-y∈B.ker ↔ B x=B y := by change B (x-y)=0 ↔ _; rw [map_sub,sub_eq_zero]
  rw [←hA,←hB,h]

private theorem selector {W X : Type*} [AddCommGroup W] [AddCommGroup X] (F G : W →+ X)
    (hs : Function.Surjective (F.prod G)) (u v : W) (hu : u+u=0) (hv : v+v=0) :
    ∃ M : (W×(Bit×Bit)) →+ ((Bit×X)×(Bit×X)), Function.Surjective M ∧
      ∀ x s t, M (x,(s,t)) =
        ((s,F (x+(if t=0 then 0 else u))),(t,G (x+(if s=0 then 0 else v)))) := by
  let S := (AddMonoidHom.fst Bit Bit).comp (AddMonoidHom.snd W (Bit×Bit))
  let T := (AddMonoidHom.snd Bit Bit).comp (AddMonoidHom.snd W (Bit×Bit))
  let U := F.comp ((AddMonoidHom.fst W (Bit×Bit)) + (CubicPlane.onBit u hu).comp T)
  let X := G.comp ((AddMonoidHom.fst W (Bit×Bit)) + (CubicPlane.onBit v hv).comp S)
  let M := (S.prod U).prod (T.prod X)
  have hM (x : W) (s t : Bit) : M (x,(s,t)) =
      ((s,F (x+(if t=0 then 0 else u))),(t,G (x+(if s=0 then 0 else v)))) := rfl
  refine ⟨M,?_,hM⟩
  rintro ⟨⟨s,p⟩,⟨t,q⟩⟩
  obtain ⟨x,hx⟩ := hs (p-F (if t=0 then 0 else u),q-G (if s=0 then 0 else v))
  have hf : F x=p-F (if t=0 then 0 else u) := congrArg Prod.fst hx
  have hg : G x=q-G (if s=0 then 0 else v) := congrArg Prod.snd hx
  refine ⟨(x,(s,t)),?_⟩
  rw [hM,map_add,map_add,hf,hg,sub_add_cancel,sub_add_cancel]

private theorem iter_add {W : Type*} [AddCommGroup W] (l : List W) (f g : W→Bit) :
    iter l (f+g)=iter l f+iter l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [iter,ih]
    funext x
    simp only [CubicSlices.d,Pi.add_apply]
    ring

/-- A disjoint-product exceptional quartic has the same two factor
kernels as the minimum slices. Affine shifts then glue the two
nine-flats, whose symmetric difference is forbidden. -/
theorem impossible {F : Word→Int} (C : PlaneChart F)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels,0≤walsh F a)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hx : QuarticClassification.TwoFlats (fun x => oddMask F (C.b+C.E (x,(1,1))))) : False := by
  classical
  let q (p : C.H×(Bit×Bit)) := oddMask F (C.b+C.E p)
  obtain ⟨A,p,hA,hp⟩ := normalize _ C.hmin₁
  obtain ⟨B,r,hB,hr⟩ := normalize _ C.hmin₂
  obtain ⟨M,P,Q,hM,hq⟩ := hx
  let U := quadEquiv.toAddMonoidHom.comp ((AddMonoidHom.fst Quadruple Quadruple).comp M)
  let V' := quadEquiv.toAddMonoidHom.comp ((AddMonoidHom.snd Quadruple Quadruple).comp M)
  have hUV : Function.Surjective (U.prod V') := fun ⟨u,v⟩ => by
    obtain ⟨x,hx⟩ := hM (quadEquiv.symm u,quadEquiv.symm v)
    have hu := congrArg Prod.fst hx
    have hv := congrArg Prod.snd hx
    refine ⟨x,Prod.ext ?_ ?_⟩
    · change quadEquiv (M x).1=u; rw [hu,quadEquiv.apply_symm_apply]
    · change quadEquiv (M x).2=v; rw [hv,quadEquiv.apply_symm_apply]
  let u := quadEquiv P
  let v := quadEquiv Q
  let u' := fun i => 1-u i
  let v' := fun i => 1-v i
  have hEx (x : C.H) : q (x,(1,1))=affineProduct u' (U x)+affineProduct v' (V' x) := by
    change oddMask F (C.b+C.E (x,(1,1)))=_
    change ∀ x : C.H, oddMask F (C.b+C.E (x,(1,1)))=(if (M x).1=P then 1 else 0)+(if (M x).2=Q then 1 else 0) at hq
    rw [hq x,product_indicator,product_indicator]
    have hu : (fun i => 1-u' i)=u := by funext i; dsimp [u']; ring
    have hv : (fun i => 1-v' i)=v := by funext i; dsimp [v']; ring
    rw [hu,hv]
    change (if (M x).1=P then 1 else 0)+(if (M x).2=Q then 1 else 0)=
      (if quadEquiv (M x).1=quadEquiv P then 1 else 0)+
        (if quadEquiv (M x).2=quadEquiv Q then 1 else 0)
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have he (z : Fin 4 → C.H) : volume A z+volume B z=volume U z+volume V' z := by
    have H := QuinticSlices.top_add q C.hdeg C.hz (1,0) (0,1) z
    change iter (List.ofFn z) (fun x => q (x,(1,1))) 0 = _ at H
    rw [funext hEx,funext hp,funext hr] at H
    have H' : iter (List.ofFn z) (fun x => affineProduct u' (U x)+affineProduct v' (V' x)) 0 =
        iter (List.ofFn z) (fun x => affineProduct u' (U x)) 0+
          iter (List.ofFn z) (fun x => affineProduct v' (V' x)) 0 := by
      change iter (List.ofFn z) ((fun x => affineProduct u' (U x))+(fun x => affineProduct v' (V' x))) 0=_
      exact congrArg (fun f : C.H→Bit => f 0) (iter_add _ _ _)
    rw [H'] at H
    simpa only [VolumeForms.product_top] using H.symm
  have hAB := QuarticUniqueness.joint_of_equal A B U V' hUV he
  obtain ⟨t,k,ht⟩ : ∃ t k : C.H, ∀ x,
      q (x,(1,1))= (if A x=A t then 1 else 0)+(if B x=B k then 1 else 0) := by
    obtain ⟨t,hTk⟩ := hUV (u,v)
    have ht : U t=u := congrArg Prod.fst hTk
    have hk : V' t=v := congrArg Prod.snd hTk
    have hInd (x : C.H) : q (x,(1,1)) = (if U x=U t then 1 else 0)+(if V' x=V' t then 1 else 0) := by
      rw [hEx,product_indicator,product_indicator]
      have h₁ : (fun i => 1-u' i)=U t := by rw [ht]; funext i; dsimp [u']; ring
      have h₂ : (fun i => 1-v' i)=V' t := by rw [hk]; funext i; dsimp [v']; ring
      rw [h₁,h₂]
    refine ⟨t,t,?_⟩
    rcases QuarticUniqueness.recover_pair A B U V' hAB hUV he with h|h
    · intro x
      rw [hInd,if_congr (equal_fibers A U h.1 x t).symm rfl rfl,
        if_congr (equal_fibers B V' h.2 x t).symm rfl rfl]
    · intro x
      rw [hInd,if_congr (equal_fibers B U h.2 x t).symm rfl rfl,
        if_congr (equal_fibers A V' h.1 x t).symm rfl rfl,add_comm]
  let p₀ := fun i => 1-p i
  let r₀ := fun i => 1-r i
  obtain ⟨a,ha⟩ := hA (p₀-A t)
  obtain ⟨b,hb⟩ := hB (r₀-B k)
  obtain ⟨N,hN,hn⟩ := selector A B hAB a b
    (CubicNormalForm.binary_add_self a) (CubicNormalForm.binary_add_self b)
  let M' := N.comp C.E.symm.toAddMonoidHom
  let S := (AddMonoidHom.fst (Bit×Cube 4) (Bit×Cube 4)).comp M'
  let T := (AddMonoidHom.snd (Bit×Cube 4) (Bit×Cube 4)).comp M'
  let β : (Bit×Cube 4)×(Bit×Cube 4) := ((1,p₀),(1,r₀))
  have hS : Function.Surjective S := fun z => by
    obtain ⟨x,hx⟩ := hN (z,0)
    exact ⟨C.E x,by change (N (C.E.symm (C.E x))).1=z; rw [C.E.symm_apply_apply,hx]⟩
  have hT : Function.Surjective T := fun z => by
    obtain ⟨x,hx⟩ := hN (0,z)
    exact ⟨C.E x,by change (N (C.E.symm (C.E x))).2=z; rw [C.E.symm_apply_apply,hx]⟩
  obtain ⟨c,hc⟩ := hN β
  let d := C.b+C.E c
  have hS' : Nat.card S.ker=512 := by
    have h := AffineFibers.card_ker S hS
    rw [show Nat.card (Bit×Cube 4)=32 by
      rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,Fintype.card_pi_const,ZMod.card]; decide] at h
    omega
  have hT' : Nat.card T.ker=512 := by
    have h := AffineFibers.card_ker T hT
    rw [show Nat.card (Bit×Cube 4)=32 by
      rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,Fintype.card_pi_const,ZMod.card]; decide] at h
    omega
  have hM' : Function.Surjective (S.prod T) := hN.comp C.E.symm.surjective
  have hcard : Nat.card (S.prod T).ker≤64 := by
    have h := AffineFibers.card_ker (S.prod T) hM'
    rw [show Nat.card ((Bit×Cube 4)×(Bit×Cube 4))=1024 by
      rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_prod,ZMod.card,Fintype.card_pi_const,ZMod.card]
      decide] at h
    omega
  apply two_flat_impossible F S T d d hS' hT' (upper_inter S T d d hcard) h0 hpos hpar
  intro x hx
  obtain ⟨⟨y,s,t⟩,hy⟩ := C.E.surjective (x-C.b)
  have he' : x=C.b+C.E (y,(s,t)) := by rw [hy,add_comm,sub_add_cancel]
  rw [he'] at hx ⊢
  change ((M' (C.b+C.E (y,(s,t)))).1=(M' (C.b+C.E c)).1 ↔
    ¬(M' (C.b+C.E (y,(s,t)))).2=(M' (C.b+C.E c)).2) at hx
  have hm (p : C.H×(Bit×Bit)) : M' (C.b+C.E p)=M' C.b+N p := by
    rw [map_add]
    change M' C.b+N (C.E.symm (C.E p))=_
    rw [C.E.symm_apply_apply]
  rw [hm,hm,hc] at hx
  change ((M' C.b).1+(N (y,(s,t))).1=(M' C.b).1+β.1 ↔
    ¬(M' C.b).2+(N (y,(s,t))).2=(M' C.b).2+β.2) at hx
  simp only [add_right_inj,hn] at hx
  change ((s,A (y+(if t=0 then 0 else a)))=(1,p₀) ↔
    (t,B (y+(if s=0 then 0 else b)))≠(1,r₀)) at hx
  change q (y,(s,t))=1
  have hbit : ∀ s : Bit,s=0 ∨ s=1 := by decide
  rcases hbit s with rfl|rfl <;> rcases hbit t with rfl|rfl
  · simp [show (0:Bit)≠1 by decide] at hx
  · have hu : B y=r₀ := by
      simpa [show (0:Bit)≠1 by decide] using hx
    change oddMask F (C.b+C.E (y,(0,1)))=1
    rw [hr,product_indicator,ite_eq_left hu]
  · have hu : A y=p₀ := by
      simpa [show (0:Bit)≠1 by decide] using hx
    change oddMask F (C.b+C.E (y,(1,0)))=1
    rw [hp,product_indicator,ite_eq_left hu]
  · have hu : (A y=A t ↔ B y≠B k) := by
      simp only [ne_eq,show (1:Bit)≠0 by decide,ite_false,Prod.mk.injEq,true_and,map_add,ha,hb] at hx
      have H (a b c : Cube 4) : a+(b-c)=b ↔ a=c := by rw [←add_sub_assoc,sub_eq_iff_eq_add,add_comm b c,add_left_inj]
      simpa only [H] using hx
    rw [ht y]
    have hh (P Q : Prop) [Decidable P] [Decidable Q] (h : P ↔ ¬Q) :
        (if P then (1:Bit) else 0)+(if Q then 1 else 0)=1 := by
      by_cases hP : P
      · rw [ite_eq_left hP,ite_eq_right (h.mp hP),add_zero]
      · have hQ : Q := Classical.byContradiction (fun he => hP (h.mpr he))
        rw [ite_eq_right hP,ite_eq_left hQ,zero_add]
    exact hh _ _ hu

#print axioms impossible
end Zaremsky.QuinticDisjoint
