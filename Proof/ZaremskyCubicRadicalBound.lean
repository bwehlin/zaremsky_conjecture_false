import ZaremskyQuinticDisjoint

namespace Zaremsky.CubicRadicalBound
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.CubicNormalForm Zaremsky.CubicLeading Zaremsky.QuadraticWalsh
open Zaremsky.CubicContractions Zaremsky.QuadraticDivisors
open Zaremsky.TopDerivatives

private theorem translate_polar {T : Type*} [AddCommGroup T] (Q : T → Bit)
    (B : RankTwoPolar.Form T) (hB : ∀ x y, B y x = Q (x+y)+Q x+Q y+Q 0)
    (b x y : T) : B y x = Q (b+(x+y))+Q (b+x)+Q (b+y)+Q b := by
  have h := hB (b+x) y
  have hb := hB b y
  rw [map_add,add_assoc] at h
  calc
    B y x = B y b + B y x + B y b := by
      rw [add_comm (B y b) (B y x),add_assoc,binary_add_self,add_zero]
    _ = _ := by
      rw [h,hb,add_assoc b x y]
      have hh (p q r s t u : Bit) :
          p+q+(r+s)+(t+u+r+s)=p+q+t+u := by revert p q r s t u; decide
      exact hh _ _ _ _ _ _


variable {W : Type*} [AddCommGroup W] [Module Bit W] [Fintype W]

/-- The cubic section of a nonminimum quartic exceptional slice
has at most 64 radical directions on its 2048-point domain. -/
theorem small (f : W → Bit) (hf : degree 3 f) (hW : Fintype.card W=2048)
    (hwt : 256<weight f ∧ weight f<512) (S : AddSubgroup W)
    (hS : ∀ x∈S, ∀ y z, leading f x y z=0) : Nat.card S ≤ 64 := by
  classical
  rcases low_weight_classification f hf (by omega) (by omega) with hmin|hquad|hflat
  · omega
  · obtain ⟨ℓ,A,Q,B,hℓ,hB,_,hidx,hf⟩ := hquad
    letI : Fintype ℓ.ker := Fintype.ofFinite _
    let P := restrictPolar B ℓ
    have hp : ∀ x y z, leading f x y z=productForm ℓ B x y z := by
      intro x y z
      rw [funext hf,leading_linear_quadratic Q B hB]
      rfl
    obtain ⟨v,hv⟩ := AffineSection.surjective_bit ℓ hℓ 1
    obtain ⟨b,hb⟩ := AffineSection.surjective_bit ℓ hℓ (1-A)
    have hP : P≠0 := by
      intro h
      change 4<P.ker.index at hidx
      rw [h,AddMonoidHom.ker_zero,AddSubgroup.index_top] at hidx
      omega
    have hNE : ∃ y z : ℓ.ker, P z y≠0 := by
      by_contra! hn
      apply hP
      apply AddMonoidHom.ext
      intro z
      apply AddMonoidHom.ext
      intro y
      exact hn y z
    obtain ⟨y,z,hyz⟩ := hNE
    have hker (x : S) : ℓ x.val=0 := by
      have h := hS x.val x.property y.val z.val
      rw [hp,productForm,show ℓ y.val=0 from y.property,show ℓ z.val=0 from z.property,
        zero_mul,zero_mul,add_zero,add_zero] at h
      change ℓ x.val*P z y=0 at h
      exact (mul_eq_zero.mp h).resolve_right hyz
    let lift (x : S) : ℓ.ker := ⟨x.val,hker x⟩
    have hLift (x : S) : lift x∈P.ker := by
      change P (lift x)=0
      ext y
      have H := hS x.val x.property v y.val
      rw [hp,productForm,hker x,hv,show ℓ y.val=0 from y.property,
        zero_mul,one_mul,zero_mul,zero_add,add_zero] at H
      have Hsym : B x.val y.val=B y.val x.val := by rw [hB,hB,add_comm y.val x.val]; ring
      exact Hsym.trans H
    have hC : Nat.card S≤Nat.card P.ker := Nat.card_le_card_of_injective
      (fun x => (⟨lift x,hLift x⟩:P.ker)) (fun x y he => Subtype.ext
        (congrArg (fun z : P.ker => z.val.val) he))
    let R (x : ℓ.ker) := Q (b+x.val)
    have hRq (x : ℓ.ker) : f (b+x.val)=R x := by
      rw [hf,map_add,hb,show ℓ x.val=0 from x.property,add_zero]
      have h : A+(1-A)=1 := by ring
      rw [h,one_mul]
    have hwtR : weight R=weight f := by
      unfold weight
      apply Finset.card_bij (fun x _ => b+x.val)
      · intro x hx
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
        rwa [hRq]
      · intro x _ y _ he
        exact Subtype.ext (add_left_cancel he)
      · intro x hx
        simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx
        have hℓx : ℓ x=1-A := by
          rw [hf] at hx
          exact (by decide : ∀ a x q : Bit,(a+x)*q=1 → x=1-a) A (ℓ x) (Q x) hx
        let y : ℓ.ker := ⟨x-b,by change ℓ (x-b)=0; rw [map_sub,hℓx,hb,sub_self]⟩
        have hy : b+y.val=x := by change b+(x-b)=x; rw [add_comm,sub_add_cancel]
        exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←hRq,hy,hx]⟩,hy⟩
    have hpolar (x y : ℓ.ker) : P y x=R (x+y)+R x+R y+R 0 := by
      simpa only [P,restrictPolar,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
        AddMonoidHom.comp_apply,AddSubgroup.subtype_apply,AddSubgroup.coe_add,
        AddSubgroup.coe_zero,R,add_zero] using translate_polar Q B hB b x.val y.val
    have hcard : Fintype.card ℓ.ker=1024 := by
      have h := AffineSection.ker_half ℓ hℓ
      rw [hW,Nat.card_eq_fintype_card] at h
      omega
    let s := transform R 0
    have hs := bias_eq R
    change s=_ at hs
    rw [hcard,hwtR] at hs
    have hs0 : 0<s := by omega
    obtain ⟨k,hk⟩ := bias_power 10 hcard R ⟨P,hpolar⟩ hs0
    change s=(2:Int)^k at hk
    have hle : k≤8 := by
      by_cases hh : k≤8
      · exact hh
      exfalso
      have H : (2:Int)^9 ≤ (2:Int)^k := pow_le_pow_right₀ (by decide) (by omega)
      rw [←hk] at H
      norm_num at H
      omega
    have hle' : s≤256 := by
      have H : (2:Int)^k≤(2:Int)^8 := pow_le_pow_right₀ (by decide) hle
      rw [←hk] at H
      norm_num at H
      exact H
    have hsq := square_dichotomy R P hpolar hs0 0
    simp only [AddMonoidHom.zero_apply,implies_true,if_true,hcard] at hsq
    change s^2=1024*((radical P).card:Int) at hsq
    have hrp : (radical P).card=Nat.card P.ker := by
      letI : Fintype P.ker := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype (p:=fun x : ℓ.ker => x∈P.ker)]
      exact congrArg Finset.card (Finset.filter_congr (fun x _ => by simp [radical]))
    rw [hrp] at hsq
    have hh := mul_nonneg (show 0≤256-s by omega) (show 0≤256+s by omega)
    have hx : (Nat.card P.ker : Int) ≤ 64 := by nlinarith only [hsq,hh]
    omega
  · obtain ⟨a,b,c,d,e,g,A,B,C,D,E,G,hs,hprod⟩ := hflat
    let U := coords a b c
    let V := coords d e g
    have hpair (x y z : W) : leading f x y z =
        volume a b c x y z+volume d e g x y z := by
      rw [funext hprod,leading_add,leading_product,leading_product]
    have hsub : S≤(U.prod V).ker := by
      intro x hx
      have ha : a x=0 ∧ b x=0 ∧ c x=0 := by
        apply (volume_radical a b c (fun u => by
          obtain ⟨y,hy⟩ := hs (u,0)
          exact ⟨y,congrArg Prod.fst hy⟩) x).mp
        intro y z
        obtain ⟨y',hy'⟩ := hs (U y,0)
        obtain ⟨z',hz'⟩ := hs (U z,0)
        have hy : U y'=U y := congrArg Prod.fst hy'
        have hz : U z'=U z := congrArg Prod.fst hz'
        have hv : V y'=0 := congrArg Prod.snd hy'
        have H := hS x hx y' z'
        rw [hpair,volume_cross,volume_cross] at H
        change CubicContractions.dot (cross (U x) (U y')) (U z') + CubicContractions.dot (cross (V x) (V y')) (V z')=0 at H
        rw [hy,hz,hv,map_zero] at H
        simpa only [volume_cross,show ∀ u : Trip,CubicContractions.dot 0 u=0 by decide,add_zero] using H
      have hb : d x=0 ∧ e x=0 ∧ g x=0 := by
        apply (volume_radical d e g (fun u => by
          obtain ⟨y,hy⟩ := hs (0,u)
          exact ⟨y,congrArg Prod.snd hy⟩) x).mp
        intro y z
        obtain ⟨y',hy'⟩ := hs (0,V y)
        obtain ⟨z',hz'⟩ := hs (0,V z)
        have hy : V y'=V y := congrArg Prod.snd hy'
        have hz : V z'=V z := congrArg Prod.snd hz'
        have hu : U y'=0 := congrArg Prod.fst hy'
        have H := hS x hx y' z'
        rw [hpair,volume_cross,volume_cross] at H
        change CubicContractions.dot (cross (U x) (U y')) (U z') + CubicContractions.dot (cross (V x) (V y')) (V z')=0 at H
        rw [hy,hz,hu,map_zero] at H
        simpa only [volume_cross,show ∀ u : Trip,CubicContractions.dot 0 u=0 by decide,zero_add] using H
      exact Prod.ext (Prod.ext ha.1 (Prod.ext ha.2.1 ha.2.2)) (Prod.ext hb.1 (Prod.ext hb.2.1 hb.2.2))
    have h := (U.prod V).ker.card_mul_index
    have hC : Nat.card (Trip×Trip)=64 := by
      rw [Nat.card_eq_fintype_card]
      simp [Trip,Fintype.card_prod,ZMod.card]
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top,hC,
      Nat.card_eq_fintype_card (α:=W),hW] at h
    have hh := AddSubgroup.card_le_of_le hsub
    omega

#print axioms small
end Zaremsky.CubicRadicalBound
