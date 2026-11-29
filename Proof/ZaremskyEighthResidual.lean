import ZaremskyEighthRankSix

namespace Zaremsky.EighthResidual
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.DiagonalFour Zaremsky.TailContainer
open Zaremsky.MaskChart Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.EighthMask Zaremsky.EighthPhysical Zaremsky.EighthAnnihilator
open Zaremsky.WalshNorm Zaremsky.ResidualSamples Zaremsky.TwoFlatObstruction
open Zaremsky.QuadraticWeight

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem counts_parity (F : Word→Int) (v : V)
    (hp : ∀ a∈labels,0≤walsh F a) :
    ((counts F (encode v):Int)%2=1) ↔ mask F 2048 v=1 := by
  rw [counts_cast F hp]
  exact (ZMod.intCast_eq_intCast_iff' _ 1 2).symm

/-- The positive remainder obtained by removing the odd eighths has
exactly the paired slots as its spectrum, at the integer scale 4096. -/
theorem raw_remainder (F : Word→Int) (C : Chart F (8*256) 16 2)
    (hp : ∀ a∈labels,0≤walsh F a) (hd : ∀ a∈labels,walsh F a%2048=0)
    (a : Label) : walsh (L C) a.val=16777216*(counts F a/2:Nat) := by
  classical
  have hW : walsh F a.val=2048*(counts F a:Int) := by
    have H := hd _ a.property
    rw [counts_cast F hp]
    omega
  have hl : walsh (L C) a.val =
      4096*(walsh F a.val-2*walsh (physical (flat C)) a.val)-walsh (J C) a.val := by
    unfold L G
    rw [walsh_sub _ _ _ a.property,scale,walsh_sub _ _ _ a.property,scale]
  have hN : Fintype.card C.H=64 := C.card
  have hA := raw_indicator (flat C) 512 (by rw [hN]; decide) a
  rw [hl,hW,hA,rawJ]
  by_cases h : a∈points (flat C)
  · rw [ite_eq_left h]
    obtain ⟨t,_,ht⟩ := Finset.mem_map.mp h
    change point (flat C) t=a at ht
    have ht' := (point_eq C t).symm.trans ht
    rw [←ht,P_at]
    have hq := C.eval t
    change mask F 2048 (C.b+C.incl t)=C.q t at hq
    have h' := counts_parity F (C.b+C.incl t) hp
    rw [ht',hq] at h'
    rw [ht]
    unfold phase
    split <;> rename_i he
    · have ho : (counts F a:Int)%2≠1 := fun h=>zero_ne_one (he.symm.trans (h'.mp h))
      push_cast
      omega
    · have hbit : ∀ b : Bit,b≠0 → b=1 := by decide
      have ho := h'.mpr (hbit _ he)
      push_cast
      omega
  · rw [ite_eq_right h,P_off C a h]
    obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj a
    have ho : mask F 2048 v=0 := by
      apply C.off
      rintro ⟨t,ht⟩
      exact h (Finset.mem_map.mpr ⟨t,Finset.mem_univ _,by
        change point (flat C) t=a
        rw [point_eq,←ht,hv]⟩)
    have he := counts_parity F v hp
    rw [hv,ho] at he
    have H : (counts F a:Int)%2≠1 := fun h=>zero_ne_one (he.mp h)
    push_cast
    omega

theorem remainder_value (F : Word→Int) (C : Chart F (8*256) 16 2)
    (hp : ∀ a∈labels,0≤walsh F a) (hd : ∀ a∈labels,walsh F a%2048=0) (x : V) :
    L C (encode x).val = 1024*((residual F:Int)-2*(weight (read F 0 x):Int)) := by
  have h := walsh_involution (L C) _ (encode x).property
  rw [walsh_sum] at h
  simp only [raw_remainder F C hp hd,mul_assoc,←Finset.mul_sum] at h
  have hChar (a : Label) : χ (encode x).val a.val=
      1-2*(if χ (encode x).val a.val=χ (encode x).val (encode 0).val then 0 else 1) := by
    rw [encode_zero,FlatRemoval.chi_origin]
    rcases chi_cases (encode x).val a.val with h|h <;> rw [h] <;> decide
  have hTerm (a : Label) : (counts F a/2:Nat)*χ (encode x).val a.val =
      (counts F a/2:Nat)-2*(if χ (encode x).val a.val=χ (encode x).val (encode 0).val then 0 else (counts F a/2:Nat):Int) := by
    by_cases hE : χ (encode x).val a.val=χ (encode x).val (encode 0).val
    · have hz : χ (encode x).val a.val=1 := by rw [hE,encode_zero,FlatRemoval.chi_origin]
      rw [ite_eq_left hE,hz]
      ring
    · have hz : χ (encode x).val a.val= -1 := by rw [hChar,ite_eq_right hE]; decide
      rw [ite_eq_right hE,hz]
      ring
  have h' : (∑ a : Label,(counts F a/2:Nat)*χ (encode x).val a.val)=
      (residual F:Int)-2*(disagreement F (encode 0) (encode x):Int) := by
    simp only [hTerm,Finset.sum_sub_distrib,←Finset.mul_sum]
    unfold EighthPhysical.residual disagreement
    push_cast
    rfl
  rw [h',←read_weight F 0 x] at h
  omega

#print axioms raw_remainder
#print axioms remainder_value
end Zaremsky.EighthResidual
