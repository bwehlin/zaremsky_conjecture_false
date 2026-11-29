import ZaremskyQuinticSlices

namespace Zaremsky.QuinticCoordinates
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.CubicCoordinates
variable {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]

/-- Choose a largest affine zero flat and a linear complement of its
direction space. In these coordinates the parallel-slice theorem
proves that the complement has at most four elements. -/
theorem maximal_complement_small (f : T → Bit) (hf : degree 5 f)
    (hz : ∃ x, f x = 0) (hs : 16 * weight f < Fintype.card T) :
    ∃ (b : T) (H J : Submodule Bit T) (_h : IsCompl H J),
      (∀ x : H, f (b+x.val) = 0) ∧ Nat.card J ≤ 4 ∧
      ∀ (c : T) (K : AddSubgroup T), (∀ x : K, f (c+x.val) = 0) →
        Nat.card K ≤ Nat.card H := by
  classical
  obtain ⟨b,H,hH,hMax⟩ := exists_max_zero f hz
  let V : Submodule Bit T := linearize H
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨J,hJ⟩ := Submodule.exists_isCompl (K := Bit) (V := T) V
  let e := V.prodEquivOfIsCompl J hJ
  letI : Fintype V := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  let F (p : V × J) := f (b+e p)
  have hD : degree 5 F := degree_affine_pull 5 hf e.toAddEquiv.toAddMonoidHom b
  have hZ (x : V) : F (x,0) = 0 := by
    change f (b+ e (x,0)) = 0
    rw [Submodule.coe_prodEquivOfIsCompl']
    simp only [Submodule.coe_zero,add_zero]
    exact hH x
  have hM : CubicPlane.IsMaximalZero F := by
    intro D c hzero
    let a : D →+ T := e.toAddEquiv.toAddMonoidHom.comp D.subtype
    have a_inj : Function.Injective a := e.injective.comp Subtype.val_injective
    let A : D ≃ a.range := Equiv.ofBijective (fun x => ⟨a x,⟨x,rfl⟩⟩) ⟨
      fun _ _ eq => a_inj (congrArg (fun v : a.range => v.val) eq), by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩⟩
    rw [Nat.card_congr A]
    apply hMax (b+e c) a.range
    rintro ⟨y,x,rfl⟩
    change f (b+e c+e x.val)=0
    rw [add_assoc,← map_add]
    exact hzero x
  have hd (x : T) : x+x=0 := by
    have h := add_smul (1:Bit) 1 x
    rw [show (1:Bit)+1=0 by decide,zero_smul,one_smul] at h
    exact h.symm
  have hv (x : V) : x+x=0 := Subtype.ext (hd _)
  have hj (x : J) : x+x=0 := Subtype.ext (hd _)
  have hF : weight F = weight f :=
    weight_congr f (e.toEquiv.trans (Equiv.addLeft b))
  have hcard := Fintype.card_congr e.toEquiv
  rw [Fintype.card_prod] at hcard
  have hlt : 16*weight F < Fintype.card V*Fintype.card J := by rwa [hF,hcard]
  refine ⟨b,V,J,hJ,fun x => hH x,?_,hMax⟩
  rw [Nat.card_eq_fintype_card]
  exact QuinticSlices.maximal_codimension_le_two F hD hM hZ hv hj hlt

open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer


/-- The actual step-64 odd spectrum has a maximal zero flat of
codimension at most two, unless all raw coefficients are multiples of 128. -/
theorem candidate_complement (f : Word → Int)
    (h0 : f FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, f a%2=w a%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a%128=0) ∨
      ∃ (b : V) (H J : Submodule Bit V) (_h : IsCompl H J),
        (∀ x : H, (walsh f (encode (b+x.val)).val/64)%2=0) ∧ Nat.card J≤4 := by
  classical
  rcases QuinticMask.candidate f h0 hpar hcap hpos with h | ⟨hg,hmin,hmax⟩
  · exact Or.inl h
  right
  let g (v : V) : Bit := ((walsh f (encode v).val/64 : Int):Bit)
  have he (v : V) : g v=1 ↔ (walsh f (encode v).val/64)%2=1 :=
    ZMod.intCast_eq_intCast_iff' _ 1 2
  have hcard : weight g = (Finset.univ.filter (fun a : Label => (walsh f a.val/64)%2=1)).card := by
    let e := QuadraticMaskSpectrum.wordEquiv
    have he' (a : Label) : g (e.symm a)=1 ↔ (walsh f a.val/64)%2=1 := by
      have h := he (e.symm a)
      change g (e.symm a)=1 ↔ (walsh f (e (e.symm a)).val/64)%2=1 at h
      rwa [e.apply_symm_apply] at h
    refine (weight_congr g e.symm).symm.trans ?_
    have hf : (Finset.univ.filter (fun a : Label => g (e.symm a)=1)) =
        (Finset.univ.filter (fun a : Label => (walsh f a.val/64)%2=1)) :=
      Finset.filter_congr (fun a _ => he' a)
    exact congrArg Finset.card hf
  have hN : Fintype.card V=16384 := by rw [Fintype.card_pi_const,ZMod.card]; decide
  have hh : 16*weight g<Fintype.card V := by rw [hcard,hN]; omega
  have hZ : ∃ x, g x=0 := by
    by_cases hn : ∃ x, g x=0
    · exact hn
    exfalso
    have hb (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    have H (v : V) : g v=1 := (hb _).resolve_left (fun h => hn ⟨v,h⟩)
    have h : weight g=Fintype.card V := by simp [weight,H]
    omega
  obtain ⟨b,H,J,hJ,hz,hC,_⟩ := maximal_complement_small g hg hZ hh
  refine ⟨b,H,J,hJ,fun x => ?_,hC⟩
  exact (ZMod.intCast_eq_intCast_iff' _ 0 2).mp (hz x)

#print axioms maximal_complement_small
#print axioms candidate_complement
end Zaremsky.QuinticCoordinates
