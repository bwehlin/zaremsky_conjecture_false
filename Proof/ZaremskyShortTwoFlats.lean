import ZaremskyMaskProjection
import ZaremskyBinaryDegreeDuality

namespace Zaremsky.ShortTwoFlats
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicOrthogonal
open Zaremsky.CubicSlices Zaremsky.VolumeForms Zaremsky.GeneralPlane Zaremsky.PureTop
open Zaremsky.ProjectionRanks Zaremsky.MaskProjection

variable {A : Type*} [AddCommGroup A] [Module Bit A] [Fintype A]

omit [Fintype A] in
theorem no_hyperplane (q : A→Bit) (h : Function.Injective (evaluation q)) :
    ¬ InHyperplane q := by
  rintro ⟨l,b,hl,hb⟩
  let F : Affine A := (VolumeRankOne.linear l,b)
  have hF : evaluation q F=0 := by
    funext a
    change l a.val+b=0
    rw [hb _ a.property]
    exact CubicNormalForm.binary_add_self b
  have H := congrArg Prod.fst (h (hF.trans (map_zero (evaluation q)).symm))
  apply hl
  ext x
  exact congrArg (fun L : Module.Dual Bit A=>L x) H

omit [Module Bit A] in
theorem fiber_card {B : Type*} [AddCommGroup B] [Fintype B] [DecidableEq B] (L : A→+B)
    (hL : Function.Surjective L) (b : B) :
    (Finset.univ.filter (fun x=>L x=b)).card * Fintype.card B = Fintype.card A := by
  classical
  obtain ⟨z,hz⟩ := hL b
  let S := Finset.univ.filter (fun x=>L x=b)
  let e : L.ker ≃ {x // x∈S} := {
    toFun := fun x=>⟨z+x.val,by simp [S,map_add,hz,show L x.val=0 from x.property]⟩
    invFun := fun x=>⟨x.val-z,by
      have h := (Finset.mem_filter.mp x.property).2
      change L x.val=b at h
      change L (x.val-z)=0
      rw [map_sub,h,hz,sub_self]⟩
    left_inv := fun x=>Subtype.ext (by simp [add_comm])
    right_inv := fun x=>Subtype.ext (by simp [add_comm]) }
  have H := L.ker.card_mul_index
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hL,AddSubgroup.card_top,
    Nat.card_eq_fintype_card (α:=A),Nat.card_eq_fintype_card (α:=B),
    Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe] at H
  exact H

omit [Module Bit A] in
theorem summarize_two (q : A→Bit) (n : Nat) (h : TwoFlats n q) (hn : 0<n)
    (N s j : Nat) (hN : Fintype.card A=N) (hs : s*2^n=N) (hj : j*(2^n*2^n)=N) :
    weight q+2*j=2*s ∧ ∃ t≠(0:A),s-2*j≤pairEnds q t := by
  classical
  obtain ⟨L,M,c,d,hsurj,hq⟩ := h
  have hL : Function.Surjective L := fun x=>by obtain ⟨a,ha⟩:=hsurj (x,0); exact ⟨a,congrArg Prod.fst ha⟩
  have hM : Function.Surjective M := fun x=>by obtain ⟨a,ha⟩:=hsurj (0,x); exact ⟨a,congrArg Prod.snd ha⟩
  let U := Finset.univ.filter (fun x=>L x=c)
  let V := Finset.univ.filter (fun x=>M x=d)
  have hCard : Fintype.card (Cube n)=2^n := by rw [Fintype.card_pi_const,ZMod.card]
  have hU : U.card=s := by
    have H := fiber_card L hL c
    rw [hCard,hN,←hs] at H
    exact Nat.eq_of_mul_eq_mul_right (by positivity) H
  have hV : V.card=s := by
    have H := fiber_card M hM d
    rw [hCard,hN,←hs] at H
    exact Nat.eq_of_mul_eq_mul_right (by positivity) H
  have hI (z : Cube n) : (U ∩ (Finset.univ.filter (fun x=>M x=z))).card=j := by
    have H := fiber_card (L.prod M) hsurj (c,z)
    rw [Fintype.card_prod,hCard,hN,←hj] at H
    have he : (Finset.univ.filter (fun x=> (L.prod M) x=(c,z))) =
        U ∩ (Finset.univ.filter (fun x=>M x=z)) := by ext x; simp [U,Prod.ext_iff]
    rw [he] at H
    exact Nat.eq_of_mul_eq_mul_right (by positivity) H
  have hW : weight q+2*j=2*s := by
    let u (x : A) : Bit := if L x=c then 1 else 0
    let v (x : A) : Bit := if M x=d then 1 else 0
    have uE : ones u=U := by ext x; rw [ones_mem]; by_cases hh : L x=c <;> simp [u,U,hh]
    have vE : ones v=V := by ext x; rw [ones_mem]; by_cases hh : M x=d <;> simp [v,V,hh]
    have eq : q=(fun x=>u x+v x) := funext hq
    have H := weight_xor u v
    rw [←eq,←card_ones u,←card_ones v,uE,vE,hU,hV,hI d] at H
    omega
  refine ⟨hW,?_⟩
  let z : Cube n := fun _=>1
  have hz : z≠0 := fun h=>one_ne_zero (congrFun h ⟨0,hn⟩)
  obtain ⟨t,ht⟩ := hsurj (0,z)
  have htL : L t=0 := congrArg Prod.fst ht
  have htM : M t=z := congrArg Prod.snd ht
  have ht0 : t≠0 := fun h=>hz (htM.symm.trans (by rw [h,map_zero]))
  let V' := Finset.univ.filter (fun x=>M x=d-z)
  have hGood : U \ (V∪V') ⊆ Finset.univ.filter (fun x=>q x*q (x+t)=1) := by
    intro x hx
    have ⟨hU,hBad⟩ := Finset.mem_sdiff.mp hx
    have hc : L x=c := (Finset.mem_filter.mp hU).2
    have hd : M x≠d := fun h=>hBad (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    have hd' : M (x+t)≠d := by
      intro H
      apply hBad
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      rw [map_add,htM] at H
      rw [←H,add_sub_cancel_right]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [hq x,hq (x+t),hc,map_add L,htL,hc,add_zero]
    rw [if_neg hd,if_neg hd']
    simp
  have hC := Finset.card_sdiff_add_card_inter U (V∪V')
  have hI' : (U∩(V∪V')).card≤2*j := by
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (by change (U∩V).card+(U∩V').card≤_; rw [hI d,hI (d-z)]; omega)
  have hS := Finset.card_le_card hGood
  change (U\(V∪V')).card≤pairEnds q t at hS
  rw [hU] at hC
  exact ⟨t,ht0,by omega⟩

#print axioms summarize_two
end Zaremsky.ShortTwoFlats
