import ZaremskyQuinticExceptionalRank

namespace Zaremsky.QuinticSupported
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.CubicSlices Zaremsky.VolumeForms
open Zaremsky.TopDerivatives Zaremsky.QuinticFlatObstructions
open Zaremsky.LeadingForms (affineProduct)
open Zaremsky.QuinticCaseSplit Zaremsky.QuinticExceptionalRank

private theorem iter_zero {T : Type*} [AddCommGroup T] (l : List T) :
    iter l (fun _ : T => (0:Bit))=fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [iter,ih]
    funext x
    simp [CubicSlices.d]

/-- A supported exceptional slice forces either a common selector on
all three slices or an impossibly large radical. -/
theorem impossible {F : Word→Int} (C : PlaneChart F)
    (ℓ : C.H →+ Bit) (a : Bit) (hℓ : ℓ≠0)
    (hSupp : ∀ x,oddMask F (C.b+C.E (x,(1,1)))=1 → ℓ x=a) : False := by
  classical
  let q (p : C.H×(Bit×Bit)) := oddMask F (C.b+C.E p)
  let r (x : C.H) := q (x,(1,1))
  have hR : degree 4 r ∧ (256<weight r ∧ weight r<512) := C.hex
  obtain ⟨A,p,hA,hp⟩ := QuinticDisjoint.normalize _ C.hmin₁
  obtain ⟨B,s,hB,hs⟩ := QuinticDisjoint.normalize _ C.hmin₂
  have htop (v : Fin 4 → C.H) :
      iter (List.ofFn v) r 0=volume A v+volume B v := by
    have H := QuinticSlices.top_add q C.hdeg C.hz (1,0) (0,1) v
    change iter (List.ofFn v) r 0 = _ at H
    rw [funext hp,funext hs] at H
    simpa only [VolumeForms.product_top] using H
  let A' := A.comp ℓ.ker.subtype
  let B' := B.comp ℓ.ker.subtype
  have hEq (v : Fin 4→ℓ.ker) : volume A' v=volume B' v := by
    obtain ⟨b,hb⟩ := AffineSection.surjective_bit ℓ hℓ (a+1)
    have he (x : ℓ.ker) : r (b+x.val)=0 := by
      have hbit : ∀ t : Bit,t=0 ∨ t=1 := by decide
      refine (hbit _).resolve_right (fun H => ?_)
      have h := hSupp _ H
      rw [map_add,hb,show ℓ x.val=0 from x.property,add_zero] at h
      exact (by decide : ∀ a : Bit,a+1≠a) a h
    have hw := pull_top ℓ.ker.subtype b r hR.1 v
    change iter (List.ofFn v) (fun x => r (b+x.val)) 0 =
      iter (List.ofFn (fun i => (v i).val)) r 0 at hw
    rw [funext he,iter_zero,htop] at hw
    change (0:Bit)=volume A' v+volume B' v at hw
    exact (by decide : ∀ x y : Bit,0=x+y → x=y) _ _ hw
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
    let L := ℓ.prod A
    let S := L.ker
    have hS (x : C.H) (hx : x∈S) : radicalOf (n:=4) r x := by
      have hL : L x=0 := hx
      have hℓx : ℓ x=0 := congrArg Prod.fst hL
      have hAx : A x=0 := congrArg Prod.snd hL
      let y : ℓ.ker := ⟨x,hℓx⟩
      have hBx : B x=0 := by
        change B' y=0
        apply (volume_radical B' hB' y).mp
        intro i v hi
        rw [←hEq]
        exact volume_of_zero A' v i (by rw [hi]; exact hAx)
      intro i v hi
      rw [htop,volume_of_zero A v i (by rwa [hi]),volume_of_zero B v i (by rwa [hi]),add_zero]
    have hsmall := QuinticExceptionalRank.small r hR.1 C.hcard hR.2 ℓ a hℓ hSupp S hS
    have hc : Nat.card (Bit×Cube 4)=32 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,Fintype.card_pi_const,ZMod.card]
      decide
    have hle : Nat.card L.range≤32 :=
      (Nat.card_le_card_of_injective L.range.subtype Subtype.val_injective).trans (le_of_eq hc)
    have h := L.ker.card_mul_index
    rw [AddSubgroup.index_ker,Nat.card_eq_fintype_card (α:=C.H),C.hcard] at h
    change Nat.card S*Nat.card L.range=4096 at h
    have hu := Nat.mul_le_mul hsmall hle
    omega
  · have hB' : ¬ Function.Surjective B' := fun h => hA' (hRestr.mpr h)
    have hKA : ∀ x∈A.ker, ℓ x=0 :=
      (restriction_zero_iff A ℓ hℓ hA).mp ((volume_zero_iff A').mpr hA')
    have hKB : ∀ x∈B.ker, ℓ x=0 :=
      (restriction_zero_iff B ℓ hℓ hB).mp ((volume_zero_iff B').mpr hB')
    obtain ⟨x,hx⟩ := hA (fun i => 1-p i)
    obtain ⟨y,hy⟩ := hB (fun i => 1-s i)
    have hOneA (z : C.H) (hz : q (z,(1,0))=1) : ℓ z=ℓ x := by
      have hh := congrArg (fun v : Bit => v) (hp z)
      change q (z,(1,0))=affineProduct p (A z) at hh
      rw [hz] at hh
      have HA := product_const_on A p ℓ hKA z x hh.symm
        (by rw [QuinticDisjoint.product_indicator,ite_eq_left hx])
      exact HA
    have hOneB (z : C.H) (hz : q (z,(0,1))=1) : ℓ z=ℓ y := by
      have hh := hs z
      change q (z,(0,1))=affineProduct s (B z) at hh
      rw [hz] at hh
      exact product_const_on B s ℓ hKB z y hh.symm
        (by rw [QuinticDisjoint.product_indicator,ite_eq_left hy])
    let γ (u : Bit×Bit) : Bit := if u=(1,0) then ℓ x else if u=(0,1) then ℓ y else a
    have hg (u : Bit×Bit) (hu : u≠0) (z : C.H) (hz : q (z,u)=1) : ℓ z=γ u := by
      have hCases : ∀ u : Bit×Bit,u=0 ∨ u=(1,0) ∨ u=(0,1) ∨ u=(1,1) := by decide
      rcases (hCases u).resolve_left hu with he|he|he
      · subst u
        simpa [γ] using hOneA z hz
      · subst u
        simpa [γ,show (0,1)≠((1,0):Bit×Bit) by decide] using hOneB z hz
      · subst u
        simpa [γ,show (1,1)≠((1,0):Bit×Bit) by decide,show (1,1)≠((0,1):Bit×Bit) by decide]
          using hSupp z hz
    obtain ⟨v,hv⟩ := AffineSection.surjective_bit ℓ hℓ 1
    obtain ⟨c,K,hi,hZ⟩ := SliceEnlarge.enlarge q C.hz ℓ v hv
      (CubicNormalForm.binary_add_self v) γ hg
    have hbound := CubicPlane.maximal_bound C.hmax K hi c hZ
    rw [Nat.card_prod,show Nat.card (Bit×Bit)=4 by
      rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]] at hbound
    have hh := AffineSection.ker_half ℓ hℓ
    rw [Nat.card_eq_fintype_card (α:=C.H),C.hcard] at hbound
    rw [C.hcard] at hh
    omega

#print axioms impossible
end Zaremsky.QuinticSupported
