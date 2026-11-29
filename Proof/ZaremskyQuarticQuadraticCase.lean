import ZaremskyQuarticChart
import ZaremskyQuarticEvenTest

namespace Zaremsky.QuarticQuadraticCase
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight Zaremsky.TopDerivatives Zaremsky.CubicNormalForm
open Zaremsky.QuarticChart Zaremsky.QuarticCarrier Zaremsky.QuarticSpectrum Zaremsky.QuarticRemainder
open Zaremsky.TwoFlatObstruction

variable {F : Word → Int}

noncomputable section

private theorem surjective_bit {T : Type} [AddCommGroup T] (ℓ : T →+ Bit) (hl : ℓ≠0) :
    Function.Surjective ℓ := by
  have hcases : ∀ t : Bit, t=0 ∨ t=1 := by decide
  intro z
  rcases hcases z with rfl|rfl
  · exact ⟨0,map_zero _⟩
  · by_contra! h
    apply hl
    ext x
    exact (hcases _).resolve_right (h x)

private theorem translate_polar {T : Type} [AddCommGroup T] (Q : T → Bit)
    (B : RankTwoPolar.Form T) (hB : ∀ x y, B y x=Q (x+y)+Q x+Q y+Q 0)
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

/-- The carrier selector of a cubic slice cuts out a 4096-point quadratic carrier. -/
theorem extract_carrier (C : Chart F) (hc : QuadraticCarrier C.q) : Nonempty (Carrier F) := by
  classical
  obtain ⟨ℓ,A,Q,B,hl,hB,_,_,hq⟩ := hc
  have hs := surjective_bit ℓ hl
  obtain ⟨b,hb⟩ := hs (1-A)
  let : Fintype ℓ.ker := Fintype.ofFinite _
  let R (x : ℓ.ker) := Q (b+x.val)
  have hi : ℓ.ker.index = 2 := by
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top,
      Nat.card_eq_fintype_card,ZMod.card]
  have hcard : Fintype.card ℓ.ker = 4096 := by
    have H := ℓ.ker.card_mul_index
    rw [hi,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,C.hcard] at H
    omega
  let incl : ℓ.ker →+ V :=
    (C.E.toAddMonoidHom.comp (AddMonoidHom.inl C.H Bit)).comp ℓ.ker.subtype
  have hinj : Function.Injective incl := C.E.injective.comp (fun _ _ h =>
    Subtype.ext (congrArg Prod.fst h))
  have hSel (x : ℓ.ker) : C.q (b+x.val)=R x := by
    rw [hq,map_add,hb,show ℓ x.val=0 from x.property,add_zero,add_sub_cancel,one_mul]
  have hφ (x : C.H) (hx : C.q x=1) : ℓ x=1-A := by
    rw [hq] at hx
    have h : ∀ A a q : Bit, (A+a)*q=1 → a=1-A := by decide
    exact h A (ℓ x) (Q x) hx
  have hwt : weight R = weight C.q := by
    unfold weight
    apply Finset.card_bij (fun x _ => b+x.val)
    · intro x hx
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
      rwa [hSel]
    · intro x _ y _ he
      exact Subtype.ext (add_left_cancel he)
    · intro z hz
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz
      have hZ : z-b ∈ ℓ.ker := by
        change ℓ (z-b)=0
        rw [map_sub,hφ z hz,hb,sub_self]
      let x : ℓ.ker := ⟨z-b,hZ⟩
      have hx : b+x.val=z := by change b+(z-b)=z; rw [add_comm,sub_add_cancel]
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← hSel,hx,hz]⟩,hx⟩
  have hn : 0<weight R := by rw [hwt]; have h := C.hweight.1; omega
  have hR : ∃ x, R x=1 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hn
    exact ⟨x,(Finset.mem_filter.mp hx).2⟩
  refine ⟨{
    H := ℓ.ker
    incl := incl
    inj := hinj
    b := C.b+C.E (b,1)
    q := R
    hcard := hcard
    hquad := ?_
    hmask := ?_
    hweight := by rw [hwt]; exact C.hweight.2
    hnzero := hR }⟩
  · refine ⟨QuadraticDivisors.restrictPolar B ℓ,?_⟩
    intro x y
    simpa only [QuadraticDivisors.restrictPolar, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddMonoidHom.comp_apply, AddSubgroup.subtype_apply, R, AddSubgroup.coe_add,
      AddSubgroup.coe_zero, add_zero] using translate_polar Q B hB b x.val y.val
  · intro x
    change ((walsh F (encode (C.b+C.E (b,1)+C.E (x.val,0))).val/32 : Int):Bit)=R x
    rw [add_assoc,← map_add,Prod.mk_add_mk,add_zero,C.hmask,one_mul,hSel]

private theorem bias_cases (C : Carrier F) :
    QuarticSpectrum.bias C ≤ 128 ∨ QuarticSpectrum.bias C = 256 ∨
      QuarticSpectrum.bias C = 512 ∨ QuarticSpectrum.bias C = 1024 ∨
      QuarticSpectrum.bias C = 2048 := by
  let s := QuarticSpectrum.bias C
  have h := bias_eq C.q
  rw [C.hcard] at h
  change s = _ at h
  have hp : 0 < weight C.q := by
    obtain ⟨p,hp⟩ := C.hnzero
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨j,hj⟩ := bias_power 12 C.hcard C.q C.hquad (bias_pos C)
  change s = _ at hj
  have hlt : j < 12 := by
    by_contra! hn
    have H : (2:Int)^12 ≤ (2:Int)^j := pow_le_pow_right₀ (by decide) hn
    rw [← hj] at H
    norm_num at H
    omega
  change s ≤ 128 ∨ s=256 ∨ s=512 ∨ s=1024 ∨ s=2048
  by_cases he : j ≤ 7
  · left
    have H : (2:Int)^j ≤ (2:Int)^7 := pow_le_pow_right₀ (by decide) he
    simpa [hj] using H
  · have H : j=8 ∨ j=9 ∨ j=10 ∨ j=11 := by omega
    rcases H with z|z|z|z <;> norm_num [hj,z]

private theorem medium_impossible (C : Carrier F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hpos : ∀ a∈labels, 0≤walsh F a)
    (hs : QuarticSpectrum.bias C=256 ∨ QuarticSpectrum.bias C=512 ∨ QuarticSpectrum.bias C=1024) :
    False := by
  let s := 4*QuarticSpectrum.bias C
  have hcase : s=1024 ∨ s=2048 ∨ s=4096 := by dsimp [s]; omega
  have he := support_energy C
  have hE := QuarticEvenSupport.even_support C
  have hsupp : (support C).card ≤ 1024 := by
    generalize (support C).card = m at he ⊢
    rcases hs with h|h|h <;> rw [h] at he <;> norm_num at he <;> omega
  have hH : if s=4096 then ((support C).filter (fun a => w a.val%2=0)).card ≤ 64
      else if s=2048 then ((support C).filter (fun a => w a.val%2=0)).card ≤ 256
      else ((support C).filter (fun a => w a.val%2=0)).card ≤ 576 := by
    generalize hm : (support C).card = m at he
    rcases hs with h|h|h <;> rw [h] at he <;> norm_num at he
    · rw [ite_eq_right (by dsimp [s]; omega),ite_eq_right (by dsimp [s]; omega)]
      omega
    · rw [ite_eq_right (by dsimp [s]; omega),ite_eq_left (by dsimp [s]; omega)]
      have h := Finset.card_filter_le (s := support C) (p := fun a => w a.val%2=0)
      omega
    · rw [ite_eq_left (by dsimp [s]; omega)]
      have h := Finset.card_filter_le (s := support C) (p := fun a => w a.val%2=0)
      omega
  have hn : WalshNorm.rawNorm (G C) ≤ 98304+4*s := by
    have h := norm C h0 (positive C hpos)
    dsimp [s]
    omega
  obtain ⟨t,ht,hEven,htwo⟩ := QuarticEvenTest.even_test (G C) (L C) (J C) s (support C)
    hcase hH hn (L0 C h0) (positive C hpos)
    (fun a _ => decomp C a) (parity C hpar) (J_bound C) (J_off C)
  have ht0 : t.val ≠ FlatRemoval.origin := by
    intro h
    have hp := bias_pos C
    have he := J_off C t ht
    unfold J at he
    rw [h,walsh_origin] at he
    omega
  exact CarrierCorrection.off_support_two_impossible (G C) (L C) (J C) s (support C)
    (by omega) (by omega) (L0 C h0) (positive C hpos) (fun a _ => decomp C a) (parity C hpar)
    (J_off C) t ht0 ht hEven htwo

private theorem large_impossible (C : Carrier F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hcap : ∀ a∈labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a∈labels, 0≤walsh F a)
    (hs : QuarticSpectrum.bias C = 2048) : False := by
  classical
  obtain ⟨B,hB⟩ := C.hquad
  have hm : 4 * weight C.q = Fintype.card C.H := by
    have h := bias_eq C.q
    change QuarticSpectrum.bias C = _ at h
    rw [hs,C.hcard] at h
    rw [C.hcard]
    omega
  obtain ⟨a,_,ha,hidx⟩ := min_coset C.q B hB hm
  have hc : Nat.card B.ker = 1024 := by
    have h := B.ker.card_mul_index
    rw [hidx,Nat.card_eq_fintype_card (α:=C.H),C.hcard] at h
    omega
  let : Fintype B.ker := Fintype.ofFinite _
  let A : IndexedFlat B.ker :=
    ⟨encode (C.b+C.incl a),fun x => encode (C.incl x.val),
      by simp only [AddSubgroup.coe_zero,map_zero]; exact encode_zero,
      fun x y => by simp only [AddSubgroup.coe_add,map_add]; exact encode_add _ _,
      fun _ _ h => Subtype.ext (C.inj (encode_inj h))⟩
  have hk : (32:Int)*(Fintype.card B.ker : Int) = 32768 := by
    rw [← Nat.card_eq_fintype_card,hc]
    decide
  have hA (x : B.ker) : point A x = encode (C.b+C.incl (a+x.val)) := by
    apply Subtype.ext
    have h := (encode_add (C.b+C.incl a) (C.incl x.val)).symm
    change xorWord (encode (C.b+C.incl a)).val (encode (C.incl x.val)).val =
      (encode (C.b+C.incl (a+x.val))).val
    rwa [map_add,← add_assoc]
  have hdom (i : Word) (hi : i ∈ labels) : walsh (physical A) i ≤ walsh F i := by
    let I : Label := ⟨i,hi⟩
    change walsh (physical A) I.val ≤ walsh F I.val
    rw [raw_indicator A 32 hk]
    by_cases he : I ∈ points A
    · obtain ⟨t,_,ht⟩ := Finset.mem_map.mp he
      change point A t=I at ht
      have hq : C.q (a+t.val) = 1 := (ha _).mpr (by
        rw [add_comm,add_sub_cancel_right]
        exact t.property)
      have h := (C.hmask (a+t.val)).trans hq
      rw [← hA,ht] at h
      have ho := (ZMod.intCast_eq_intCast_iff' _ 1 2).mp h
      have hp := hpos i hi
      change 0 ≤ walsh F I.val at hp
      rw [ite_eq_left he]
      omega
    · rw [ite_eq_right he]
      exact hpos i hi
  have h := RecoveryCandidate.dominated_flat_small A F h0 hpar hcap hdom
  rw [← Nat.card_eq_fintype_card,hc] at h
  omega

theorem impossible (C : Carrier F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hcap : ∀ a∈labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a∈labels, 0≤walsh F a) : False := by
  rcases bias_cases C with h|h|h|h|h
  · have hp := bias_pos C
    have hn := norm C h0 (positive C hpos)
    apply BentCorrection.small_correction_impossible (G C) (L C) (J C)
      4096 (4*QuarticSpectrum.bias C) (by decide) (by omega) (by omega)
      (G0 C h0) (L0 C h0) (positive C hpos) (fun a ha => J_bound C ⟨a,ha⟩)
      (fun a _ => decomp C a) (parity C hpar)
    change Zaremsky.WalshNorm.rawNorm (G C) ≤ _
    omega
  · exact medium_impossible C h0 hpar hpos (Or.inl h)
  · exact medium_impossible C h0 hpar hpos (Or.inr (Or.inl h))
  · exact medium_impossible C h0 hpar hpos (Or.inr (Or.inr h))
  · exact large_impossible C h0 hpar hcap hpos h

#print axioms extract_carrier
#print axioms impossible
end
end Zaremsky.QuarticQuadraticCase
