import ZaremskyGeneralVolumeUniqueness

namespace Zaremsky.GeneralPlane
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.VolumeForms Zaremsky.TopDerivatives Zaremsky.LeadingForms
open Zaremsky.GeneralSliceSurplus Zaremsky.QuinticExceptionalRank

variable {W : Type*} [AddCommGroup W] [Module Bit W] [Fintype W]

def InHyperplane (f : W→Bit) : Prop :=
  ∃ (ℓ : W→+Bit) (a : Bit), ℓ≠0 ∧ ∀ x,f x=1 → ℓ x=a

def TwoFlats (r : Nat) (f : W→Bit) : Prop :=
  ∃ (A B : W→+Cube r) (p q : Cube r), Function.Surjective (A.prod B) ∧
    ∀ x, f x=(if A x=p then 1 else 0)+(if B x=q then 1 else 0)

private theorem iter_zero {T : Type*} [AddCommGroup T] (l : List T) :
    iter l (fun _ : T => (0:Bit))=fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [iter,ih]
    funext x
    simp [CubicSlices.d]

omit [Module Bit W] [Fintype W] in
private theorem restr_eq {r : Nat} (f : W→Bit) (hf : degree r f)
    (A B : W→+Cube r) (h : ∀ v,iter (List.ofFn v) f 0=volume A v+volume B v)
    (ℓ : W→+Bit) (a : Bit) (hℓ : ℓ≠0) (hSup : ∀ x,f x=1 → ℓ x=a) :
    ∀ v, volume (A.comp ℓ.ker.subtype) v=volume (B.comp ℓ.ker.subtype) v := by
  intro v
  obtain ⟨b,hb⟩ := AffineSection.surjective_bit ℓ hℓ (a+1)
  have he (x : ℓ.ker) : f (b+x.val)=0 := by
    have hbit : ∀ t : Bit,t=0 ∨ t=1 := by decide
    refine (hbit _).resolve_right (fun H => ?_)
    have h := hSup _ H
    rw [map_add,hb,show ℓ x.val=0 from x.property,add_zero] at h
    exact (by decide : ∀ a : Bit,a+1≠a) a h
  have hw := pull_top ℓ.ker.subtype b f hf v
  change iter (List.ofFn v) (fun x => f (b+x.val)) 0 =
    iter (List.ofFn (fun i => (v i).val)) f 0 at hw
  rw [funext he,iter_zero,h] at hw
  change (0:Bit)=volume (A.comp ℓ.ker.subtype) v+volume (B.comp ℓ.ker.subtype) v at hw
  exact (by decide : ∀ x y : Bit,0=x+y → x=y) _ _ hw

/-- A supported exceptional slice is impossible in all these degrees.
If both restricted determinants vanish the common selector enlarges
the zero flat; if not, their sum is a single top determinant. -/
theorem supported_impossible {n : Nat} (hn : 3≤n) (q : W×(Bit×Bit)→Bit)
    (hdeg : degree (n+2) q) (hz : ∀ x,q (x,0)=0)
    (hm : CubicPlane.IsMaximalZero q)
    (hmin₁ : IsProduct (n+1) (fun x => q (x,(1,0))))
    (hmin₂ : IsProduct (n+1) (fun x => q (x,(0,1))))
    (hw₀ : Fintype.card W < 2^(n+1)*weight (fun x => q (x,(1,1))))
    (hw : 2^n*weight (fun x => q (x,(1,1)))<Fintype.card W)
    (hsup : InHyperplane (fun x => q (x,(1,1)))) : False := by
  classical
  let f (x : W) := q (x,(1,1))
  have hf : degree (n+1) f := by
    have h := slice_degree_drop (n+1) hdeg (AddMonoidHom.inl W (Bit×Bit)) 0
      (fun x => by simpa using hz x) (0,(1,1))
    simpa using h
  obtain ⟨A,p,hA,hp⟩ := hmin₁
  obtain ⟨B,s,hB,hs⟩ := hmin₂
  change ∀ x,q (x,(1,0))=affineProduct p (A x) at hp
  change ∀ x,q (x,(0,1))=affineProduct s (B x) at hs
  have ht (v : Fin (n+1)→W) : iter (List.ofFn v) f 0=volume A v+volume B v := by
    have H := QuinticSlices.top_add q hdeg hz (1,0) (0,1) v
    change iter (List.ofFn v) f 0=_ at H
    rw [funext hp,funext hs] at H
    simpa only [VolumeForms.product_top] using H
  obtain ⟨ℓ,a,hℓ,hSup⟩ := hsup
  let A' := A.comp ℓ.ker.subtype
  let B' := B.comp ℓ.ker.subtype
  have hEq (v : Fin (n+1)→ℓ.ker) : volume A' v=volume B' v :=
    restr_eq f hf A B ht ℓ a hℓ hSup v
  have hRestr : Function.Surjective A' ↔ Function.Surjective B' := by
    constructor
    · intro hA'
      by_contra hB'
      apply (volume_zero_iff A').mp _ hA'
      exact fun v => (hEq v).trans ((volume_zero_iff B').mpr hB' v)
    · intro hB'
      by_contra hA'
      apply (volume_zero_iff B').mp _ hB'
      exact fun v => (hEq v).symm.trans ((volume_zero_iff A').mpr hA' v)
  by_cases hA' : Function.Surjective A'
  · have hB' := hRestr.mp hA'
    rcases VolumeRankOne.sum_is_pure A B ℓ hℓ hA' hB' hEq with hzero|⟨L,hL,hpure⟩
    · have hlow : degree n f := PureTop.degree_lower f hf (fun v => (ht v).trans (hzero v))
      have hpos : 0<weight f := by
        by_contra! h
        have hl : weight f=0 := by omega
        change Fintype.card W<2^(n+1)*weight f at hw₀
        rw [hl,mul_zero] at hw₀
        omega
      have hh := PureTop.gap_at_least_three n hn f hlow hpos
      change 2^n*weight f<Fintype.card W at hw
      rcases hh with h|h
      · omega
      · omega
    · have hh := PureTop.minimum_of_pure_top hn f hf hw L hL (fun v => (ht v).trans (hpure v))
      exact (Nat.ne_of_lt hw₀) hh.symm
  · have hB' : ¬ Function.Surjective B' := fun h => hA' (hRestr.mpr h)
    have hKA : ∀ x∈A.ker, ℓ x=0 :=
      (restriction_zero_iff A ℓ hℓ hA).mp ((volume_zero_iff A').mpr hA')
    have hKB : ∀ x∈B.ker, ℓ x=0 :=
      (restriction_zero_iff B ℓ hℓ hB).mp ((volume_zero_iff B').mpr hB')
    obtain ⟨x,hx⟩ := hA (fun i => 1-p i)
    obtain ⟨y,hy⟩ := hB (fun i => 1-s i)
    have hOneA (z : W) (hz : q (z,(1,0))=1) : ℓ z=ℓ x :=
      product_const_on A p ℓ hKA z x ((hp z).symm.trans hz)
        (by rw [PureTop.product_indicator,ite_eq_left hx])
    have hOneB (z : W) (hz : q (z,(0,1))=1) : ℓ z=ℓ y :=
      product_const_on B s ℓ hKB z y ((hs z).symm.trans hz)
        (by rw [PureTop.product_indicator,ite_eq_left hy])
    let γ (u : Bit×Bit) : Bit := if u=(1,0) then ℓ x else if u=(0,1) then ℓ y else a
    have hg (u : Bit×Bit) (hu : u≠0) (z : W) (hz : q (z,u)=1) : ℓ z=γ u := by
      have hCases : ∀ u : Bit×Bit,u=0 ∨ u=(1,0) ∨ u=(0,1) ∨ u=(1,1) := by decide
      rcases (hCases u).resolve_left hu with he|he|he
      · subst u
        simpa [γ] using hOneA z hz
      · subst u
        simpa [γ,show (0,1)≠((1,0):Bit×Bit) by decide] using hOneB z hz
      · subst u
        simpa [γ,show (1,1)≠((1,0):Bit×Bit) by decide,show (1,1)≠((0,1):Bit×Bit) by decide]
          using hSup z hz
    obtain ⟨v,hv⟩ := AffineSection.surjective_bit ℓ hℓ 1
    obtain ⟨c,K,hi,hZ⟩ := SliceEnlarge.enlarge q hz ℓ v hv
      (CubicNormalForm.binary_add_self v) γ hg
    have hbound := CubicPlane.maximal_bound hm K hi c hZ
    rw [Nat.card_prod,show Nat.card (Bit×Bit)=4 by
      rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]] at hbound
    have hh := AffineSection.ker_half ℓ hℓ
    rw [Nat.card_eq_fintype_card (α:=W)] at hbound
    have hW : 0<Fintype.card W := Fintype.card_pos
    omega

private theorem equal_fibers {W : Type*} [AddCommGroup W] {n : Nat} (A B : W →+ Cube n)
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

def consEquiv (r : Nat) : (Bit×Cube r) ≃+ Cube (r+1) where
  toFun v := Fin.cons v.1 v.2
  invFun v := (v 0,Fin.tail v)
  left_inv v := by rcases v with ⟨x,y⟩; simp
  right_inv v := Fin.cons_self_tail v
  map_add' v w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- Jointly independent factors in the exceptional slice extend to
two jointly independent affine flats on the full plane chart. -/
theorem glue {r : Nat} (hr : 3≤r) (q : W×(Bit×Bit)→Bit)
    (hdeg : degree (r+1) q) (hz : ∀ x,q (x,0)=0)
    (hmin₁ : IsProduct r (fun x => q (x,(1,0))))
    (hmin₂ : IsProduct r (fun x => q (x,(0,1))))
    (hex : TwoFlats r (fun x => q (x,(1,1)))) : TwoFlats (r+1) q := by
  classical
  obtain ⟨A,p,hA,hp⟩ := hmin₁
  obtain ⟨B,s,hB,hs⟩ := hmin₂
  obtain ⟨U,V,u,v,hUV,hq⟩ := hex
  change ∀ x,q (x,(1,0))=affineProduct p (A x) at hp
  change ∀ x,q (x,(0,1))=affineProduct s (B x) at hs
  change ∀ x,q (x,(1,1))= (if U x=u then 1 else 0)+(if V x=v then 1 else 0) at hq
  let u' := fun i => 1-u i
  let v' := fun i => 1-v i
  have hu : (fun i => 1-u' i)=u := by funext i; dsimp [u']; ring
  have hv : (fun i => 1-v' i)=v := by funext i; dsimp [v']; ring
  have hEx (x : W) : q (x,(1,1))=affineProduct u' (U x)+affineProduct v' (V x) := by
    rw [hq,PureTop.product_indicator,PureTop.product_indicator,hu,hv]
  have he (z : Fin r→W) : volume A z+volume B z=volume U z+volume V z := by
    have H := QuinticSlices.top_add q hdeg hz (1,0) (0,1) z
    change iter (List.ofFn z) (fun x => q (x,(1,1))) 0 = _ at H
    rw [funext hEx,funext hp,funext hs] at H
    have H' : iter (List.ofFn z) (fun x => affineProduct u' (U x)+affineProduct v' (V x)) 0 =
        iter (List.ofFn z) (fun x => affineProduct u' (U x)) 0+
          iter (List.ofFn z) (fun x => affineProduct v' (V x)) 0 := by
      change iter (List.ofFn z) ((fun x => affineProduct u' (U x))+(fun x => affineProduct v' (V x))) 0=_
      exact congrArg (fun f : W→Bit => f 0) (iter_add _ _ _)
    rw [H'] at H
    simpa only [VolumeForms.product_top] using H.symm
  have hAB := GeneralVolumeUniqueness.joint_of_equal (by omega) A B U V hUV he
  obtain ⟨t,ht⟩ := hUV (u,v)
  have ht₁ : U t=u := congrArg Prod.fst ht
  have ht₂ : V t=v := congrArg Prod.snd ht
  have hR (x : W) :
      q (x,(1,1))= (if A x=A t then 1 else 0)+(if B x=B t then 1 else 0) := by
    rw [hq,←ht₁,←ht₂]
    rcases GeneralVolumeUniqueness.recover_pair hr A B U V hAB hUV he with h|h
    · rw [if_congr (equal_fibers A U h.1 x t).symm rfl rfl,
        if_congr (equal_fibers B V h.2 x t).symm rfl rfl]
    · rw [if_congr (equal_fibers B U h.2 x t).symm rfl rfl,
        if_congr (equal_fibers A V h.1 x t).symm rfl rfl,add_comm]
  let p₀ := fun i => 1-p i
  let s₀ := fun i => 1-s i
  obtain ⟨a,ha⟩ := hA (p₀-A t)
  obtain ⟨b,hb⟩ := hB (s₀-B t)
  obtain ⟨N,hN,hn⟩ := selector A B hAB a b
    (CubicNormalForm.binary_add_self a) (CubicNormalForm.binary_add_self b)
  let N₁ := (consEquiv r).toAddMonoidHom.comp
    ((AddMonoidHom.fst (Bit×Cube r) (Bit×Cube r)).comp N)
  let N₂ := (consEquiv r).toAddMonoidHom.comp
    ((AddMonoidHom.snd (Bit×Cube r) (Bit×Cube r)).comp N)
  refine ⟨N₁,N₂,consEquiv r (1,p₀),consEquiv r (1,s₀),?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨z,hz⟩ := hN ((consEquiv r).symm x,(consEquiv r).symm y)
    refine ⟨z,Prod.ext ?_ ?_⟩
    · change consEquiv r (N z).1=x
      rw [congrArg Prod.fst hz,(consEquiv r).apply_symm_apply]
    · change consEquiv r (N z).2=y
      rw [congrArg Prod.snd hz,(consEquiv r).apply_symm_apply]
  · rintro ⟨x,i,j⟩
    change q (x,(i,j))=(if consEquiv r (N (x,(i,j))).1=consEquiv r (1,p₀) then 1 else 0)+
      (if consEquiv r (N (x,(i,j))).2=consEquiv r (1,s₀) then 1 else 0)
    rw [hn]
    simp only [EmbeddingLike.apply_eq_iff_eq,Prod.mk.injEq]
    have hbit : ∀ s : Bit,s=0 ∨ s=1 := by decide
    rcases hbit i with rfl|rfl <;> rcases hbit j with rfl|rfl
    · rw [show q (x,(0,0))=0 from hz x]
      simp [show (0:Bit)≠1 by decide]
    · rw [hs x,PureTop.product_indicator]
      simp [show (0:Bit)≠1 by decide,s₀]
    · rw [hp x,PureTop.product_indicator]
      simp [show (0:Bit)≠1 by decide,p₀]
    · rw [hR]
      simp only [show (1:Bit)≠0 by decide,ite_false,true_and,map_add,ha,hb]
      have H (a b c : Cube r) : a+(b-c)=b ↔ a=c := by
        rw [←add_sub_assoc,sub_eq_iff_eq_add,add_comm b c,add_left_inj]
      simp only [H]

#print axioms supported_impossible
#print axioms glue
end Zaremsky.GeneralPlane
