import ZaremskyMaskChart

namespace Zaremsky.MaskFlatExclusion
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer
open Zaremsky.AffineBaseline Zaremsky.MaskChart Zaremsky.TwoFlatObstruction
open Zaremsky.GeneralPlane Zaremsky.GeneralSliceSurplus Zaremsky.VolumeForms

noncomputable section

variable {F : Word→Int} {k : Int} {m r : Nat}

local instance {H U : Type} [AddCommGroup H] [AddCommGroup U] [Fintype H]
    (A : H→+U) : Fintype A.ker := Fintype.ofFinite _

def flat (C : Chart F k m r) {U : Type} [AddCommGroup U] (A : C.H→+U) (b : C.H) :
    IndexedFlat A.ker :=
  ⟨encode (C.b+C.incl b),fun x => encode (C.incl x.val),
    by simp only [AddSubgroup.coe_zero,map_zero]; exact encode_zero,
    fun x y => by simp only [AddSubgroup.coe_add,map_add]; exact encode_add _ _,
    fun _ _ he => Subtype.ext (C.injective (encode_inj he))⟩

theorem point_flat (C : Chart F k m r) {U : Type} [AddCommGroup U]
    (A : C.H→+U) (b : C.H) (v : A.ker) :
    point (flat C A b) v = encode (C.b+C.incl (b+v.val)) := by
  apply Subtype.ext
  have h := (encode_add (C.b+C.incl b) (C.incl v.val)).symm
  change xorWord (encode (C.b+C.incl b)).val (encode (C.incl v.val)).val =
    (encode (C.b+C.incl (b+v.val))).val
  rwa [map_add,←add_assoc]

theorem mem_flat (C : Chart F k m r) {U : Type} [AddCommGroup U]
    (A : C.H→+U) (b : C.H) (x : V) :
    encode x∈points (flat C A b) ↔ ∃ y,C.b+C.incl y=x ∧ A y=A b := by
  classical
  constructor
  · intro h
    obtain ⟨v,_,hv⟩ := Finset.mem_map.mp h
    change point (flat C A b) v=encode x at hv
    rw [point_flat] at hv
    exact ⟨b+v.val,encode_inj hv,by rw [map_add,show A v.val=0 from v.property,add_zero]⟩
  · rintro ⟨y,he,hy⟩
    let v : A.ker := ⟨y-b,by change A (y-b)=0; rw [map_sub,hy,sub_self]⟩
    refine Finset.mem_map.mpr ⟨v,Finset.mem_univ _,?_⟩
    change point (flat C A b) v=encode x
    rw [point_flat]
    have hv : b+v.val=y := (add_comm b (y-b)).trans (sub_add_cancel y b)
    rw [hv,he]

theorem mem_flat_in (C : Chart F k m r) {U : Type} [AddCommGroup U]
    (A : C.H→+U) (b x : C.H) :
    encode (C.b+C.incl x)∈points (flat C A b) ↔ A x=A b := by
  rw [mem_flat]
  exact ⟨fun ⟨y,he,hy⟩ => C.injective (add_left_cancel he) ▸ hy,fun h => ⟨x,rfl,h⟩⟩

private theorem ker_card (C : Chart F k m r) (A : C.H→+Cube r)
    (hA : Function.Surjective A) : Nat.card A.ker=m := by
  have h := A.ker.card_mul_index
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hA,AddSubgroup.card_top,
    Nat.card_eq_fintype_card (α:=Cube r),Fintype.card_pi_const,ZMod.card,
    Nat.card_eq_fintype_card (α:=C.H),C.card,Nat.mul_comm (2^r) m] at h
  exact Nat.eq_of_mul_eq_mul_right (by positivity) h

theorem minimum (C : Chart F k m r) (hm : 102<m) (hk : 0<k)
    (hkm : k*(m:Int)=32768) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,0≤walsh F a)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hshape : IsProduct r C.q) : False := by
  classical
  obtain ⟨A,p,hA,he⟩ := hshape
  obtain ⟨b,hb⟩ := hA (fun i => 1-p i)
  let X := flat C A b
  have hc := ker_card C A hA
  have hraw (a : Label) := raw_indicator X k (by rw [←Nat.card_eq_fintype_card,hc]; exact hkm) a
  have hdom (a : Word) (ha : a∈labels) : walsh (physical X) a≤walsh F a := by
    let x : Label := ⟨a,ha⟩
    change walsh (physical X) x.val≤walsh F x.val
    rw [hraw x]
    by_cases hx : x∈points X
    · rw [ite_eq_left hx]
      obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj x
      rw [←hv] at hx ⊢
      obtain ⟨s,hs,hs'⟩ := (mem_flat C A b v).mp hx
      rw [←hs]
      apply MaskChart.cost F k hk hp
      rw [C.eval,he,PureTop.product_indicator,hs',hb,ite_eq_left rfl]
    · rw [ite_eq_right hx]
      exact hp _ ha
  have h := RecoveryCandidate.dominated_flat_small X F h0 hpar hcap hdom
  rw [←Nat.card_eq_fintype_card,hc] at h
  omega

theorem two (C : Chart F k m r) (hr : 3≤r) (hk : 0<k) (hkm : k*(m:Int)=32768)
    (h0 : F FlatRemoval.origin=6) (hp : ∀ a∈labels,0≤walsh F a)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hshape : TwoFlats r C.q) : False := by
  classical
  obtain ⟨A,B,p,q,hS,he⟩ := hshape
  obtain ⟨b,hb⟩ := hS (p,q)
  have hA : Function.Surjective A := fun v => by obtain ⟨x,hx⟩ := hS (v,0); exact ⟨x,congrArg Prod.fst hx⟩
  have hB : Function.Surjective B := fun v => by obtain ⟨x,hx⟩ := hS (0,v); exact ⟨x,congrArg Prod.snd hx⟩
  have ha := ker_card C A hA
  have hb' := ker_card C B hB
  let X := flat C A b
  let Y := flat C B b
  let Z := flat C (A.prod B) b
  have hI : points X∩points Y=points Z := by
    ext a
    obtain ⟨v,rfl⟩ := QuadraticMaskSpectrum.encode_surj a
    rw [Finset.mem_inter,mem_flat,mem_flat,mem_flat]
    constructor
    · rintro ⟨⟨x,hx,hAx⟩,⟨y,hy,hBy⟩⟩
      have hw := C.injective (add_left_cancel (hx.trans hy.symm))
      rw [←hw] at hBy
      exact ⟨x,hx,Prod.ext hAx hBy⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨⟨x,hx,congrArg Prod.fst he⟩,⟨x,hx,congrArg Prod.snd he⟩⟩
  have hZ : (points Z).card=Nat.card (A.prod B).ker := by
    simp only [points,Finset.card_map,Finset.card_univ,Nat.card_eq_fintype_card]
  have hC : Nat.card (A.prod B).ker*2^r=m := by
    have H := (A.prod B).ker.card_mul_index
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hS,AddSubgroup.card_top,
      Nat.card_prod,Nat.card_eq_fintype_card (α:=Cube r),Fintype.card_pi_const,ZMod.card,
      Nat.card_eq_fintype_card (α:=C.H),C.card,←Nat.mul_assoc,
      Nat.mul_comm ((Nat.card (A.prod B).ker)*2^r) (2^r)] at H
    exact Nat.eq_of_mul_eq_mul_left (by positivity) H
  have hs : 8*(points Z).card≤m := by
    have h := pow_le_pow_right₀ (by decide : 1≤(2:Nat)) hr
    have H := Nat.mul_le_mul_left (Nat.card (A.prod B).ker) h
    rw [hC,←hZ] at H
    simpa only [Nat.mul_comm,show (2:Nat)^3=8 by decide] using H
  apply TwoFlatObstruction.impossible F X Y k hk.le
    (by rw [←Nat.card_eq_fintype_card,ha]; exact hkm)
    (by rw [←Nat.card_eq_fintype_card,hb']; exact hkm)
    (by rw [hI]
        have H : 8*((points Z).card:Int)≤m := by exact_mod_cast hs
        have he := mul_le_mul_of_nonneg_left H hk.le
        rw [hkm] at he
        linarith only [he])
    h0 hp hpar
  intro a ha'
  obtain ⟨v,rfl⟩ := QuadraticMaskSpectrum.encode_surj a
  have hC : ∃ x,v=C.b+C.incl x := by
    by_cases he : ∃ x,v=C.b+C.incl x
    · exact he
    exfalso
    have hA : encode v∉points X := fun h => by
      obtain ⟨x,hx,_⟩ := (mem_flat C A b v).mp h
      exact he ⟨x,hx.symm⟩
    have hB : encode v∉points Y := fun h => by
      obtain ⟨x,hx,_⟩ := (mem_flat C B b v).mp h
      exact he ⟨x,hx.symm⟩
    exact hA (ha'.mpr hB)
  obtain ⟨v,hv⟩ := hC
  rw [hv] at ha' ⊢
  rw [mem_flat_in,mem_flat_in] at ha'
  have hb₁ : A b=p := congrArg Prod.fst hb
  have hb₂ : B b=q := congrArg Prod.snd hb
  rw [hb₁,hb₂] at ha'
  apply MaskChart.cost F k hk hp
  rw [C.eval,he]
  by_cases hh : A v=p
  · rw [ite_eq_left hh,ite_eq_right (ha'.mp hh),add_zero]
  · rw [ite_eq_right hh,ite_eq_left (Classical.byContradiction (fun h => hh (ha'.mpr h))),zero_add]

#print axioms minimum
#print axioms two
end
end Zaremsky.MaskFlatExclusion
