import ZaremskyCubicTwoFlat
import ZaremskyQuadraticMaskSpectrum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod

namespace Zaremsky.CubicCoordinates
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices

variable {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]

/-- Over the binary field every additive subgroup is a linear subspace. -/
def linearize (H : AddSubgroup T) : Submodule Bit T :=
  { H with
    smul_mem' := by
      intro r x hx
      have h (a : Bit) : a=0 ∨ a=1 := by revert a; decide
      rcases h r with rfl | rfl
      · simpa using H.zero_mem
      · simpa using hx }

omit [Module Bit T] in
theorem exists_max_zero (f : T → Bit) (hz : ∃ x, f x = 0) :
    ∃ (b : T) (H : AddSubgroup T),
      (∀ x : H, f (b+x.val) = 0) ∧
      ∀ (c : T) (J : AddSubgroup T), (∀ x : J, f (c+x.val) = 0) →
        Nat.card J ≤ Nat.card H := by
  classical
  let D := (Finset.range (Fintype.card T + 1)).filter (fun k =>
    ∃ (b : T) (H : AddSubgroup T), (∀ x : H, f (b+x.val) = 0) ∧ Nat.card H = k)
  have hbound (J : AddSubgroup T) : Nat.card J < Fintype.card T + 1 := by
    have h := Nat.card_le_card_of_injective (fun x : J => x.val) Subtype.val_injective
    rw [← Nat.card_eq_fintype_card (α := T)]
    omega
  have hD : D.Nonempty := by
    obtain ⟨b,hb⟩ := hz
    refine ⟨Nat.card (⊥ : AddSubgroup T), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hbound _),b,⊥,?_ ,rfl⟩⟩
    intro x
    have hx : x.val = 0 := x.property
    rwa [hx,add_zero]
  obtain ⟨b,H,hH,hc⟩ := (Finset.mem_filter.mp (Finset.max'_mem D hD)).2
  refine ⟨b,H,hH,fun c J hJ => ?_⟩
  rw [hc]
  exact Finset.le_max' D _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (hbound _),c,J,hJ,rfl⟩)

omit [AddCommGroup T] [Module Bit T] in
theorem weight_congr {U : Type*} [Fintype U] (f : T → Bit) (e : U ≃ T) :
    weight (fun x => f (e x)) = weight f := by
  classical
  let A : Finset U := Finset.univ.filter (fun x => f (e x) = 1)
  let B : Finset T := Finset.univ.filter (fun x => f x = 1)
  change A.card = B.card
  have h : A.map e.toEmbedding = B := by
    ext x
    simp [A,B,Equiv.toEmbedding_apply,e.apply_symm_apply]
  rw [← h,Finset.card_map]

/-- Choose a largest affine zero flat and a linear complement of its
direction space. In these coordinates the parallel-slice theorem
proves that the complement has at most four elements. -/
theorem maximal_complement_small (f : T → Bit) (hf : degree 3 f)
    (hz : ∃ x, f x = 0) (hs : 4 * weight f < Fintype.card T) :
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
  have hD : degree 3 F := degree_affine_pull 3 hf e.toAddEquiv.toAddMonoidHom b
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
  have hcV : Fintype.card V = 2^(Module.finrank Bit V) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := V))
  have hF : weight F = weight f :=
    weight_congr f (e.toEquiv.trans (Equiv.addLeft b))
  have hcard := Fintype.card_congr e.toEquiv
  rw [Fintype.card_prod] at hcard
  have hlt : 4*weight F < Fintype.card V*Fintype.card J := by rwa [hF,hcard]
  refine ⟨b,V,J,hJ,fun x => hH x,?_,hMax⟩
  rw [Nat.card_eq_fintype_card]
  exact CubicPlane.maximal_codimension_le_two _ hcV F hD hM hZ hv hj hlt

open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer Zaremsky.QuadraticPolar

/-- The actual odd mask at raw step sixteen admits the zero flat
and the complement of size at most four, unless divisibility rises. -/
theorem candidate_complement (f : Word → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a % 32 = 0) ∨
      ∃ (b : V) (H J : Submodule Bit V) (_h : IsCompl H J),
        (∀ x : H, (walsh f (encode (b+x.val)).val / 16) % 2 = 0) ∧ Nat.card J ≤ 4 := by
  classical
  rcases DenominatorTen.candidate_branch f h0 hpar hcap hpos with h | ⟨q,hq,_,hw⟩
  · exact Or.inl h
  right
  let g (v : V) : Bit := (q.eval (bitsWord v) : Bit)
  have hg (v : V) : g v = (walsh f (encode v).val / 16 : Int) := by
    change (q.eval (encode v).val : Bit) =
      ((walsh f (encode v).val / 16 : Int) : Bit)
    apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr
    exact (hq _ (encode v).property).symm
  have he (v : V) : g v = 1 ↔ (walsh f (encode v).val / 16) % 2 = 1 := by
    rw [hg]
    exact ZMod.intCast_eq_intCast_iff' _ 1 2
  have hcard : weight g = (Finset.univ.filter (fun a : Label => (walsh f a.val / 16) % 2 = 1)).card := by
    let e := QuadraticMaskSpectrum.wordEquiv
    have he' (a : Label) : g (e.symm a) = 1 ↔ (walsh f a.val / 16) % 2 = 1 := by
      have h' := he (e.symm a)
      change g (e.symm a) = 1 ↔ (walsh f (e (e.symm a)).val / 16) % 2 = 1 at h'
      rwa [e.apply_symm_apply] at h'
    refine (weight_congr g e.symm).symm.trans ?_
    have hf : (Finset.univ.filter (fun a : Label => g (e.symm a)=1)) =
        (Finset.univ.filter (fun a : Label => (walsh f a.val / 16) % 2 = 1)) :=
      Finset.filter_congr (fun a _ => he' a)
    exact congrArg Finset.card hf
  have hn : Fintype.card V = 16384 := by rw [Fintype.card_pi_const,ZMod.card]; decide
  have hlt : 4 * weight g < Fintype.card V := by rw [hcard,hn]; omega
  have hz : ∃ v, g v = 0 := by
    by_cases hnz : ∃ v, g v = 0
    · exact hnz
    exfalso
    have hb (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    have hall (v : V) : g v = 1 := (hb _).resolve_left (fun h => hnz ⟨v,h⟩)
    have hf : weight g = Fintype.card V := by simp [weight,hall]
    omega
  obtain ⟨b,H,J,hj,hb,hcard,_⟩ := maximal_complement_small g (cubic_degree q) hz hlt
  refine ⟨b,H,J,hj,fun x => ?_,hcard⟩
  have h := hb x
  rw [hg] at h
  exact (ZMod.intCast_eq_intCast_iff' _ 0 2).mp h

#print axioms maximal_complement_small
#print axioms candidate_complement
end Zaremsky.CubicCoordinates
