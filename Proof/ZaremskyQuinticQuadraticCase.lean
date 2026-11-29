import ZaremskyBentCoset

namespace Zaremsky.QuinticQuadraticCase
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.QuadraticWalsh
open Zaremsky.QuinticHyperplane Zaremsky.QuinticSpectrum Zaremsky.QuinticRemainder
open Zaremsky.TwoFlatObstruction

variable {F : Word → Int}

noncomputable section
private theorem large_impossible (C : QuadraticShape F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hcap : ∀ a∈labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a∈labels, 0≤walsh F a)
    (hs : QuinticSpectrum.bias C = 1024) : False := by
  classical
  obtain ⟨B,hB⟩ := C.hquad
  have hm : 4 * weight C.q = Fintype.card C.H := by
    have h := bias_eq C.q
    change QuinticSpectrum.bias C = _ at h
    rw [hs,C.hcard] at h
    rw [C.hcard]
    omega
  obtain ⟨a,_,ha,hidx⟩ := min_coset C.q B hB hm
  have hc : Nat.card B.ker = 512 := by
    have h := B.ker.card_mul_index
    rw [hidx,Nat.card_eq_fintype_card (α:=C.H),C.hcard] at h
    omega
  let : Fintype B.ker := Fintype.ofFinite _
  let A : IndexedFlat B.ker :=
    ⟨encode (C.b+C.incl a),fun x => encode (C.incl x.val),
      by simp only [AddSubgroup.coe_zero,map_zero]; exact encode_zero,
      fun x y => by simp only [AddSubgroup.coe_add,map_add]; exact encode_add _ _,
      fun _ _ h => Subtype.ext (C.inj (encode_inj h))⟩
  have hk : (64:Int)*(Fintype.card B.ker : Int) = 32768 := by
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
    rw [raw_indicator A 64 hk]
    by_cases he : I ∈ points A
    · obtain ⟨t,_,ht⟩ := Finset.mem_map.mp he
      change point A t=I at ht
      have hq : C.q (a+t.val) = 1 := (ha _).mpr (by
        rw [add_comm,add_sub_cancel_right]
        exact t.property)
      have h := (C.hmask (a+t.val)).trans hq
      unfold QuinticFlatObstructions.oddMask at h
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

private theorem medium_impossible (C : QuadraticShape F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hpos : ∀ a∈labels, 0≤walsh F a)
    (hbias : QuinticSpectrum.bias C=128 ∨ QuinticSpectrum.bias C=256 ∨ QuinticSpectrum.bias C=512) : False := by
  classical
  obtain ⟨B,hB⟩ := C.hquad
  have h0sq := square_dichotomy C.q B hB (bias_pos C) (0 : C.H →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true,C.hcard] at h0sq
  change QuinticSpectrum.bias C^2=2048*((radical B).card:Int) at h0sq
  have hc : 1<(radical B).card := by
    rcases hbias with h|h|h <;> rw [h] at h0sq <;> norm_num at h0sq <;> omega
  have hl : ({(0:C.H)} : Finset C.H).card < (radical B).card := by simpa using hc
  obtain ⟨t,ht,ht0⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  have ht' : t∈B.ker := by simpa [radical] using ht
  have ht0' : t≠0 := by simpa using ht0
  let u := encode (C.incl t)
  have hu : u.val≠FlatRemoval.origin := by
    intro he
    rw [←encode_zero] at he
    have H : C.incl t=0 := encode_inj (Subtype.ext he)
    rw [←map_zero C.incl] at H
    exact ht0' (C.inj H)
  have hχ (a : Label) (ha : a∈support C) : χ u.val a.val=1 := by
    have hh := (QuinticEvenSupport.support_iff C B hB a).mp ha
    have he := DFunLike.congr_fun hh (⟨t,ht'⟩:B.ker)
    change probe (flat C) a.val t=0 at he
    have hp (b : Bool) : phase (toBit b)=sgn b := by cases b <;> decide
    have hz : phase (probe (flat C) a.val t)=χ a.val u.val := hp _
    rw [he,show phase 0=1 by decide,chi_symm] at hz
    exact hz.symm
  let s := 8*QuinticSpectrum.bias C
  have hs : 0<s ∧ s≤4096 := by rcases hbias with h|h|h <;> dsimp [s] <;> omega
  obtain ⟨v,hv,hEven,hTwo⟩ := BentCoset.even_test (G C) (L C) (J C) s u hu
    ⟨hs.1.le,hs.2⟩ (L0 C h0) (positive C hpos) (fun a _ => decomp C a) (parity C hpar)
    (fun a ha => J_off C a (fun h => by have he := hχ a h; omega))
  have hvH : v∉support C := fun h => by have he := hχ v h; omega
  have hv0 : v.val≠FlatRemoval.origin := by
    intro he
    rw [he,FlatRemoval.chi_origin] at hv
    omega
  have he := support_energy C
  have hcard : (support C).card<4096 := by
    generalize (support C).card = m at he ⊢
    rcases hbias with h|h|h <;> rw [h] at he <;> norm_num at he <;> omega
  have hcard' : s=4096 → (support C).card<2048 := by
    intro h
    have H : QuinticSpectrum.bias C=512 := by dsimp [s] at h; omega
    rw [H] at he
    generalize (support C).card = m at he ⊢
    norm_num at he
    omega
  exact CarrierCorrection.off_support_two_impossible_wide (G C) (L C) (J C) s (support C) hs
    hcard hcard' (L0 C h0) (positive C hpos) (fun a _ => decomp C a) (parity C hpar)
    (J_off C) v hv0 hvH hEven hTwo

/-- Every possible bias of the 2048-point quadratic carrier is impossible. -/
theorem impossible (C : QuadraticShape F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hcap : ∀ a∈labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a∈labels, 0≤walsh F a) : False := by
  have hb := bias_pos C
  obtain ⟨j,hj⟩ := bias_power 11 C.hcard C.q C.hquad hb
  change QuinticSpectrum.bias C=(2:Int)^j at hj
  have hb' := bias_eq C.q
  change QuinticSpectrum.bias C = _ at hb'
  rw [C.hcard] at hb'
  have hwt := C.hweight.1
  have hj' : j≤10 := by
    by_contra! h
    have hp : (2:Int)^11 ≤ (2:Int)^j := pow_le_pow_right₀ (by decide) h
    rw [←hj] at hp
    norm_num at hp
    omega
  by_cases h : j≤6
  · have hp : (2:Int)^j ≤ (2:Int)^6 := pow_le_pow_right₀ (by decide) h
    rw [←hj] at hp
    norm_num at hp
    have hn := norm C h0 (positive C hpos)
    apply BentCorrection.small_correction_impossible (G C) (L C) (J C)
      4096 (8*QuinticSpectrum.bias C) (by decide) (by omega) (by omega)
      (G0 C h0) (L0 C h0) (positive C hpos) (fun a ha => J_bound C ⟨a,ha⟩)
      (fun a _ => decomp C a) (parity C hpar)
    change Zaremsky.WalshNorm.rawNorm (G C) ≤ _
    omega
  · have hcases : j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases hcases with ha|ha|ha|ha <;> rw [ha] at hj <;> norm_num at hj
    · exact medium_impossible C h0 hpar hpos (Or.inl hj)
    · exact medium_impossible C h0 hpar hpos (Or.inr (Or.inl hj))
    · exact medium_impossible C h0 hpar hpos (Or.inr (Or.inr hj))
    · exact large_impossible C h0 hpar hcap hpos hj

#print axioms impossible
end
end Zaremsky.QuinticQuadraticCase
