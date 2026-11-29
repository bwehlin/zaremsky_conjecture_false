import ZaremskyGeneralSliceSurplus

namespace Zaremsky.GeneralWeightGap
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight
open Zaremsky.CubicNormalForm Zaremsky.LeadingForms Zaremsky.VolumeForms
open Zaremsky.TopDerivatives Zaremsky.GeneralSliceSurplus

theorem extend_product {W T : Type*} [AddCommGroup W] [AddCommGroup T]
    {r : Nat} (f : T→Bit) (b : T) (E : W×Bit ≃+ T) (q : W→Bit)
    (hQ : IsProduct r q) (hmask : ∀ x s,f (b+E (x,s))=s*q x) :
    IsProduct (r+1) f := by
  obtain ⟨A,c,hA,hq⟩ := hQ
  let R := (AddMonoidHom.fst W Bit).comp E.symm.toAddMonoidHom
  let S := (AddMonoidHom.snd W Bit).comp E.symm.toAddMonoidHom
  have hR (x : W) (s : Bit) : R (E (x,s))=x := congrArg Prod.fst (E.symm_apply_apply _)
  have hS (x : W) (s : Bit) : S (E (x,s))=s := congrArg Prod.snd (E.symm_apply_apply _)
  let L : T →+ Cube (r+1) := {
    toFun v := Fin.cons (S v) (A (R v))
    map_zero' := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    map_add' v w := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp }
  let a : Cube (r+1) := Fin.cons (S b) (c+A (R b))
  refine ⟨L,a,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := hA (Fin.tail y)
    refine ⟨E (x,y 0),?_⟩
    change Fin.cons (S (E (x,y 0))) (A (R (E (x,y 0))))=y
    rw [hR,hS,hx,Fin.cons_self_tail]
  · intro v
    obtain ⟨⟨x,s⟩,hx⟩ := E.surjective (v-b)
    have hv : v=b+E (x,s) := by rw [hx,add_comm,sub_add_cancel]
    rw [hv,hmask,hq]
    unfold affineProduct
    rw [Fin.prod_univ_succ]
    have H (a b c : Bit) : (a+b)+(b+c)=a+c := by revert a b c; decide
    have hL0 (z : T) : L z 0=S z := rfl
    have hLs (z : T) (i : Fin r) : L z i.succ=A (R z) i := rfl
    simp only [a,map_add,Pi.add_apply,Fin.cons_zero,Fin.cons_succ,hL0,hLs,hR,hS,H]
    rw [←add_assoc (S b) (S b) s,CubicNormalForm.binary_add_self,zero_add]

universe u

/-- The minimum-weight/three-halves gap, with an exact affine-flat
description of equality. This version propagates by degree. -/
def Gap (r : Nat) : Prop :=
  ∀ {T : Type u} [AddCommGroup T] [Module Bit T] [Fintype T]
    (f : T→Bit), degree r f → 0<weight f →
    (2^r*weight f=Fintype.card T ∧ IsProduct r f) ∨
      3*Fintype.card T≤2*(2^r*weight f)

theorem gap_four : Gap.{u} 4 := by
  intro T _ _ _ f hf hp
  rcases QuarticWeightGap.gap_form f hf hp with h|h
  · exact Or.inl ⟨h.1,QuinticDisjoint.normalize f h.2⟩
  · exact Or.inr (by simp only [←mul_assoc] at h ⊢; omega)

theorem gap_step {r : Nat} (hr : 2≤r) (hprev : Gap.{u} r) : Gap.{u} (r+1) := by
  intro T _ _ _ g hg hp
  classical
  let k : Nat := 2^r
  have hpow : 2^(r+1)=2*k := by rw [pow_succ,mul_comm]
  rw [hpow]
  by_cases hs : k*weight g<Fintype.card T
  · have hz : ∃ x, g x=0 := by
      by_cases h : ∃ x,g x=0
      · exact h
      exfalso
      have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
      have hn (x : T) : g x=1 := (hb _).resolve_left (fun he => h ⟨x,he⟩)
      have hw : weight g=Fintype.card T := by simp [weight,hn]
      rw [hw] at hs
      have hk : 1≤k := Nat.one_le_pow _ _ (by decide)
      have h := Nat.mul_le_mul_right (Fintype.card T) hk
      omega
    obtain ⟨b,H,hZ,hMax⟩ := CubicCoordinates.exists_max_zero g hz
    let W : Submodule Bit T := CubicCoordinates.linearize H
    letI : Fact (Nat.Prime 2) := ⟨by decide⟩
    obtain ⟨J,hHJ⟩ := Submodule.exists_isCompl (K:=Bit) (V:=T) W
    letI : Fintype W := Fintype.ofFinite _
    letI : Fintype J := Fintype.ofFinite _
    let E := W.prodEquivOfIsCompl J hHJ
    let f (p : W×J) := g (b+E p)
    have hd : degree (r+1) f := degree_affine_pull _ hg E.toAddEquiv.toAddMonoidHom b
    have hbase (x : W) : f (x,0)=0 := by
      change g (b+E (x,0))=0
      rw [Submodule.coe_prodEquivOfIsCompl']
      simpa using hZ x
    have hm := maximal_pull g b E.toAddEquiv hMax
    have hw : weight f=weight g :=
      CubicCoordinates.weight_congr g (E.toEquiv.trans (Equiv.addLeft b))
    have hc : Fintype.card W*Fintype.card J=Fintype.card T := by
      simpa only [Fintype.card_prod] using Fintype.card_congr E.toEquiv
    have hs' : k*weight f<Fintype.card W*Fintype.card J := by rwa [hw,hc]
    have hC : Fintype.card J≤4 := GeneralSliceSurplus.maximal_codimension_le_two hr f hd hm hbase
      binary_add_self binary_add_self hs' (fun g hg hp => hprev g hg hp)
    have hJ : Fintype.card J=2^(Module.finrank Bit J) := by
      simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=Bit) (V:=J))
    have hFin : Module.finrank Bit J≤2 := by
      by_cases hn : Module.finrank Bit J≤2
      · exact hn
      exfalso
      have he : 2^3≤(2:Nat)^(Module.finrank Bit J) :=
        pow_le_pow_right₀ (by decide) (by omega)
      rw [←hJ] at he
      omega
    have hjc : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
      have h : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
      rcases h with h|h|h <;> rw [hJ,h] <;> decide
    rcases hjc with h|h|h
    · have hj := Fintype.card_le_one_iff_subsingleton.mp h.le
      unfold weight at hp
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
      have hv := (Finset.mem_filter.mp hv).2
      obtain ⟨⟨x,z⟩,hx⟩ := E.surjective (v-b)
      have he : v=b+E (x,z) := by rw [hx,add_comm,sub_add_cancel]
      have H := hbase x
      change g (b+E (x,0))=0 at H
      rw [he,hj.elim z 0,H] at hv
      exact ((by decide : (0:Bit)≠1) hv).elim
    · obtain ⟨D⟩ := QuarticWeightGap.bit_equiv h
      let E' := (AddEquiv.prodCongr (AddEquiv.refl W) D).trans E.toAddEquiv
      let f' (x : W×Bit) := g (b+E' x)
      let q (x : W) := f' (x,1)
      have hd' : degree (r+1) f' := degree_affine_pull _ hg E'.toAddMonoidHom b
      have hz' (x : W) : f' (x,0)=0 := by
        change f (x,D 0)=0
        rw [map_zero]
        exact hbase x
      have htab (x : W) (s : Bit) : f' (x,s)=s*q x := by
        have hh (s : Bit) : s=0 ∨ s=1 := by revert s; decide
        rcases hh s with rfl|rfl
        · simpa only [zero_mul] using hz' x
        · simp [q]
      have hq : degree r q := by
        have h := slice_degree_drop r hd' (AddMonoidHom.inl W Bit) 0
          (fun x => by simpa using hz' x) (0,1)
        simpa using h
      have hw' : weight f'=weight g :=
        CubicCoordinates.weight_congr g (E'.toEquiv.trans (Equiv.addLeft b))
      have hwt (s : Bit) : weight (fun x : W => f' (x,s)) = if s=1 then weight q else 0 := by
        simp only [htab]
        have hh (s : Bit) : s=0 ∨ s=1 := by revert s; decide
        rcases hh s with rfl|rfl <;> simp [weight,show (0:Bit)≠1 by decide]
      have hwq : weight q=weight g := by
        rw [←hw',SliceSurplus.weight_sum]
        simp [hwt]
      rw [h] at hc
      have H := hprev q hq (by rwa [hwq])
      change (k*weight q=Fintype.card W ∧ IsProduct r q) ∨
        3*Fintype.card W≤2*(k*weight q) at H
      rw [hwq] at H
      rcases H with ⟨hmin,hQ⟩|hgap
      · exact Or.inl ⟨by rw [mul_assoc,hmin,mul_comm,hc],extend_product g b E' q hQ htab⟩
      · right
        rw [mul_assoc]
        omega
    · let a (y : J) := weight (fun x : W => f (x,y))
      have hhd (y : J) : degree r (fun x : W => f (x,y)) := by
        have h := slice_degree_drop r hd (AddMonoidHom.inl W J) 0
          (fun x => by simpa using hbase x) (0,y)
        simpa using h
      have hz' : a 0=0 := by simp [a,weight,hbase,show (0:Bit)≠1 by decide]
      rw [h] at hc
      let P : Finset J := Finset.univ.erase 0
      have hP : P.card=3 := by simp [P,Finset.card_erase_of_mem (Finset.mem_univ (0:J)),h]
      have he : (∑ y ∈ P,a y)=weight g := by
        have hh := Finset.sum_erase_add (Finset.univ : Finset J) a (Finset.mem_univ (0:J))
        rw [hz',add_zero] at hh
        exact hh.trans ((SliceSurplus.weight_sum f).symm.trans hw)
      have hstep (y : J) (hy : y∈P) : Fintype.card W≤k*a y := by
        have hh := hprev _ (hhd y)
          (CubicPlane.slice_ne_zero hm hbase binary_add_self y (Finset.mem_erase.mp hy).1)
        change (k*a y=Fintype.card W ∧ _) ∨ 3*Fintype.card W≤2*(k*a y) at hh
        omega
      have hh := Finset.sum_le_sum (s:=P) hstep
      simp only [Finset.sum_const,nsmul_eq_mul,hP,←Finset.mul_sum,he] at hh
      right
      rw [mul_assoc]
      omega
  · right
    rw [mul_assoc]
    omega

/-- Uniform minimum/three-halves gap in all degrees from four onward. -/
theorem gap (r : Nat) (hr : 4≤r) : Gap.{u} r := by
  induction r, hr using Nat.le_induction with
  | base => exact gap_four
  | succ r hr ih => exact gap_step (by omega) ih

#print axioms gap
end Zaremsky.GeneralWeightGap
