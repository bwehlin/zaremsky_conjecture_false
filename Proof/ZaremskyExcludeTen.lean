import ZaremskyCarrierRemainder

namespace Zaremsky.ExcludeTen
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.HyperplaneCarrier Zaremsky.CarrierSpectrum Zaremsky.CarrierRemainder
open Zaremsky.QuadraticWeight Zaremsky.TwoFlatObstruction

variable {F : Word → Int}
noncomputable section
local instance (C : Carrier F) : Fintype C.H := Fintype.ofFinite _

private theorem cardH (C : Carrier F) : Fintype.card C.H = 8192 := by
  rw [← Nat.card_eq_fintype_card,C.hcard]

private theorem bias_cases (C : Carrier F) :
    CarrierSpectrum.bias C ≤ 256 ∨ CarrierSpectrum.bias C = 512 ∨
      CarrierSpectrum.bias C = 1024 ∨ CarrierSpectrum.bias C = 2048 ∨ CarrierSpectrum.bias C = 4096 := by
  let s := CarrierSpectrum.bias C
  have h := bias_eq C.q
  rw [cardH] at h
  change s = _ at h
  have hp : 0 < weight C.q := by
    obtain ⟨p,hp⟩ := C.hnzero
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  obtain ⟨j,hj⟩ := bias_power 13 (cardH C) C.q C.hquad (bias_pos C)
  change s = _ at hj
  have hlt : j < 13 := by
    by_contra! hn
    have H : (2:Int)^13 ≤ (2:Int)^j := pow_le_pow_right₀ (by decide) hn
    rw [← hj] at H
    norm_num at H
    omega
  change s ≤ 256 ∨ s=512 ∨ s=1024 ∨ s=2048 ∨ s=4096
  by_cases he : j ≤ 8
  · left
    have H : (2:Int)^j ≤ (2:Int)^8 := pow_le_pow_right₀ (by decide) he
    simpa [hj] using H
  · have H : j=9 ∨ j=10 ∨ j=11 ∨ j=12 := by omega
    rcases H with z|z|z|z <;> norm_num [hj,z]

private theorem large_impossible (C : Carrier F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, F a%2=w a%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh F a)
    (hs : CarrierSpectrum.bias C = 4096) : False := by
  classical
  obtain ⟨B,hB⟩ := C.hquad
  have hm : 4 * weight C.q = Fintype.card C.H := by
    have h := bias_eq C.q
    change CarrierSpectrum.bias C = _ at h
    rw [hs,cardH] at h
    rw [cardH]
    omega
  obtain ⟨a,_,ha,hidx⟩ := min_coset C.q B hB hm
  have hc : Nat.card B.ker = 2048 := by
    have h := B.ker.card_mul_index
    rw [hidx,C.hcard] at h
    omega
  let : Fintype B.ker := Fintype.ofFinite _
  let A : IndexedFlat B.ker :=
    ⟨encode (C.b+a.val),fun x => encode x.val.val,encode_zero,
      fun x y => encode_add x.val.val y.val.val,
      fun _ _ h => Subtype.ext (Subtype.ext (encode_inj h))⟩
  have hk : (16:Int)*(Fintype.card B.ker : Int) = 32768 := by
    rw [← Nat.card_eq_fintype_card,hc]
    decide
  have hA (x : B.ker) : point A x = encode (C.b+(a+x.val).val) := by
    apply Subtype.ext
    have h := (encode_add (C.b+a.val) x.val.val).symm
    change xorWord (encode (C.b+a.val)).val (encode x.val.val).val =
      (encode (C.b+(a.val+x.val.val))).val
    rwa [← add_assoc]
  have hdom (i : Word) (hi : i ∈ labels) : walsh (physical A) i ≤ walsh F i := by
    let I : Label := ⟨i,hi⟩
    change walsh (physical A) I.val ≤ walsh F I.val
    rw [raw_indicator A 16 hk]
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

private theorem middle_impossible (C : Carrier F)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, F a%2=w a%2)
    (hpos : ∀ a ∈ labels, 0 ≤ walsh F a)
    (hs : CarrierSpectrum.bias C = 512 ∨ CarrierSpectrum.bias C = 1024 ∨ CarrierSpectrum.bias C = 2048) :
    False := by
  let s := 2*CarrierSpectrum.bias C
  have hss : s=1024 ∨ s=2048 ∨ s=4096 := by dsimp [s]; omega
  have hH : if s=4096 then (support C).card ≤ 32 else (support C).card ≤ 512 := by
    have he := support_energy C
    generalize (support C).card = m at he ⊢
    rcases hs with h|h|h <;> simp only [s,h] at he ⊢ <;> norm_num at he ⊢ <;> omega
  obtain ⟨t,hOff,hEven,ht⟩ := CarrierCorrection.even_test
    (G C) (L C) (J C) s (support C) hss hH (by
      have h := norm C h0 (positive C hpos)
      dsimp only [s]
      omega)
    (L0 C h0) (positive C hpos) (fun a _ => decomp C a)
    (parity C hpar) (J_bound C) (J_off C)
  have ht0 : t.val ≠ FlatRemoval.origin := by
    intro h
    have he := (J_off C t hOff)
    unfold J at he
    rw [h,walsh_origin] at he
    have hp := bias_pos C
    omega
  have hH' : (support C).card ≤ 512 := by split at hH <;> omega
  exact CarrierCorrection.off_support_two_impossible (G C) (L C) (J C) s _ (by omega) (by omega)
    (L0 C h0) (positive C hpos) (fun a _ => decomp C a) (parity C hpar) (J_off C) t ht0 hOff hEven ht

/-- The normalized denominator 2^10 is excluded in full. -/
theorem candidate_raw_divisible_thirty_two (f : Word → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    ∀ a ∈ labels, walsh f a % 32 = 0 := by
  rcases candidate_carrier f h0 hpar hcap hpos with h | h
  · exact h
  exfalso
  obtain ⟨C⟩ := h
  rcases bias_cases C with h | h | h | h | h
  · have hp := bias_pos C
    have hn := norm C h0 (positive C hpos)
    apply BentCorrection.small_correction_impossible (G C) (L C) (J C)
      4096 (2*CarrierSpectrum.bias C) (by decide) (by omega) (by omega)
      (G0 C h0) (L0 C h0) (positive C hpos) (fun a ha => J_bound C ⟨a,ha⟩)
      (fun a _ => decomp C a) (parity C hpar)
    change Zaremsky.WalshNorm.rawNorm (G C) ≤ _
    omega
  · exact middle_impossible C h0 hpar hpos (Or.inl h)
  · exact middle_impossible C h0 hpar hpos (Or.inr (Or.inl h))
  · exact middle_impossible C h0 hpar hpos (Or.inr (Or.inr h))
  · exact large_impossible C h0 hpar hcap hpos h

#print axioms candidate_raw_divisible_thirty_two
end
end Zaremsky.ExcludeTen
