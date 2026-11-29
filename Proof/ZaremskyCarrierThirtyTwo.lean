import ZaremskyCarrierThirtyTwoFull
import ZaremskyBoundaryCorrection

namespace Zaremsky.CarrierThirtyTwo
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.QuadraticWalsh Zaremsky.MaskChart
open Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.TwoFlatObstruction

variable {F : Word→Int}
noncomputable section
theorem support_iff (C : Chart F (8*64) 64 2) (B : RankTwoPolar.Form C.H)
    (hB : ∀ x t, B t x = C.q (x+t) + C.q x + C.q t + C.q 0)
    (a : Label) :
    a ∈ support C ↔ (probe (flat C) a.val).comp B.ker.subtype = 0 := by
  classical
  have he : (∀ t ∈ radical B, probe (flat C) a.val t = 0) ↔
      (probe (flat C) a.val).comp B.ker.subtype = 0 := by
    constructor
    · intro h
      ext x
      exact h x.val (by simpa only [radical,Finset.mem_filter,Finset.mem_univ,true_and,AddMonoidHom.mem_ker] using x.property)
    · intro h x hx
      have hx' : x ∈ B.ker := by simpa [radical] using hx
      exact DFunLike.congr_fun h (⟨x,hx'⟩ : B.ker)
  have h := square_dichotomy C.q B hB (bias_pos C) (probe (flat C) a.val)
  have h0 := square_dichotomy C.q B hB (bias_pos C) (0 : C.H →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true] at h0
  simp only [he,← h0] at h
  have Hχ : χ a.val (encode C.b).val ^ 2 = 1 := by
    rcases chi_cases a.val (encode C.b).val with hh|hh <;> rw [hh] <;> decide
  have h' : walsh (P C) a.val ^ 2 =
      if (probe (flat C) a.val).comp B.ker.subtype=0 then GeneralCarrierSpectrum.bias C^2 else 0 := by
    rw [P_walsh,mul_pow,Hχ,one_mul,h]
    rfl
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
  split at h' <;> rename_i hh
  · have hp := pow_pos (bias_pos C) 2
    exact iff_of_true (by intro hz; rw [hz,zero_pow (by decide)] at h'; omega) hh
  · exact iff_of_false (fun he => he (eq_zero_of_pow_eq_zero h')) hh

private theorem medium (C : Chart F (8*64) 64 2) (hq : QuadraticPolar.hasPolar C.q)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a)
    (hS : GeneralCarrierSpectrum.bias C=32 ∨ GeneralCarrierSpectrum.bias C=64) : False := by
  classical
  let s := (64:Int)*GeneralCarrierSpectrum.bias C
  obtain ⟨B,hB⟩ := hq
  have h0sq := square_dichotomy C.q B hB (bias_pos C) (0 : C.H→+Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true,C.card] at h0sq
  change GeneralCarrierSpectrum.bias C^2=256*((radical B).card:Int) at h0sq
  have hC : 1<(radical B).card := by
    rcases hS with h|h <;> rw [h] at h0sq <;> norm_num at h0sq <;> omega
  have hl : ({(0:C.H)}:Finset C.H).card<(radical B).card := by simpa using hC
  obtain ⟨t,ht,ht0⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  have ht' : t∈B.ker := by simpa [radical] using ht
  have ht0' : t≠0 := by simpa using ht0
  let u := encode (C.incl t)
  have hu : u.val≠FlatRemoval.origin := by
    intro he
    rw [←encode_zero] at he
    have H : C.incl t=0 := encode_inj (Subtype.ext he)
    rw [←map_zero C.incl] at H
    exact ht0' (C.injective H)
  have hχ (a : Label) (ha : a∈support C) : χ u.val a.val=1 := by
    have hh := (support_iff C B hB a).mp ha
    have he := DFunLike.congr_fun hh (⟨t,ht'⟩:B.ker)
    change probe (flat C) a.val t=0 at he
    have hp (b : Bool) : phase (toBit b)=sgn b := by cases b <;> decide
    have hz : phase (probe (flat C) a.val t)=χ a.val u.val := hp _
    rw [he,show phase 0=1 by decide,chi_symm] at hz
    exact hz.symm
  have hs : 0<s ∧ s≤4096 := by dsimp [s]; omega
  obtain ⟨v,hv,hEven,hTwo⟩ := BentCoset.even_test (G C) (L C) (J C) s u hu
    ⟨hs.1.le,hs.2⟩ (L0 C h0) (positive C (by decide) (by decide) hpos) (fun a _ => decomp C a) (parity C hpar)
    (fun a ha => J_off C ⟨B,hB⟩ a (fun h => by have he := hχ a h; omega))
  have hvH : v∉support C := fun h => by have he := hχ v h; omega
  have hv0 : v.val≠FlatRemoval.origin := by
    intro he
    rw [he,FlatRemoval.chi_origin] at hv
    omega
  have hE := support_energy C ⟨B,hB⟩
  have hcard : (support C).card≤4096 := by
    generalize (support C).card = m at hE ⊢
    rcases hS with h|h <;> rw [h] at hE <;> norm_num at hE <;> omega
  have hcard' : s=4096 → (support C).card<2048 := by
    intro ht
    have H : GeneralCarrierSpectrum.bias C=64 := by dsimp [s] at ht; omega
    rw [H] at hE
    generalize (support C).card = m at hE ⊢
    norm_num at hE
    omega
  have hOrigin : (⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩:Label)∈support C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change walsh (P C) FlatRemoval.origin≠0
    rw [walsh_origin]
    exact ne_of_gt (bias_pos C)
  exact BoundaryCorrection.impossible (G C) (L C) (J C) s (support C)
    hs hcard hOrigin hcard' (L0 C h0) (positive C (by decide) (by decide) hpos)
    (fun a _ => decomp C a) (parity C hpar) (J_off C ⟨B,hB⟩) v hv0 hvH hEven hTwo

/-- Every denominator-32 quadratic correction is excluded except the
maximum bias, when its one set is itself a 64-point affine flat. -/
theorem only_maximum (C : Chart F (8*64) 64 2) (hq : QuadraticPolar.hasPolar C.q)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a) : GeneralCarrierSpectrum.bias C=128 := by
  let b := GeneralCarrierSpectrum.bias C
  have hb := bias_pos C
  have hcard : Fintype.card C.H=2^8 := C.card
  obtain ⟨n,hn⟩ := bias_power 8 hcard C.q hq hb
  change b=(2:Int)^n at hn
  have hb' := bias_eq C.q
  change b=_ at hb'
  rw [hcard] at hb'
  have hl := C.hweight.1
  have hBound : b≤128 := by omega
  have hn' : n≤7 := by
    by_cases h : n≤7
    · exact h
    exfalso
    have H : (2:Int)^8≤(2:Int)^n := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hn] at H
    norm_num at H
    omega
  by_cases h : n≤3
  · exfalso
    have H : (2:Int)^n≤(2:Int)^3 := pow_le_pow_right₀ (by decide) h
    rw [←hn] at H
    norm_num at H
    let s := (64:Int)*b
    apply BentCorrection.small_correction_impossible (G C) (L C) (J C)
      4096 s (by decide) (by dsimp [s]; omega) (by dsimp [s]; omega)
      (G0 C h0) (L0 C h0) (positive C (by decide) (by decide) hpos)
      (fun a ha => J_bound C (by decide) hq ⟨a,ha⟩) (fun a _ => decomp C a) (parity C hpar)
    have H' := norm C (by decide) (by decide) h0 (positive C (by decide) (by decide) hpos)
    change WalshNorm.rawNorm (G C)≤98304+4*(64*b) at H'
    change WalshNorm.rawNorm (G C)≤100352
    omega
  have H : n=4 ∨ n=5 ∨ n=6 ∨ n=7 := by omega
  rcases H with h|h|h|h <;> rw [h] at hn <;> norm_num at hn
  · exact (CarrierThirtyTwoFull.impossible C hq hn h0 hpar hpos).elim
  · exact (medium C hq h0 hpar hpos (Or.inl hn)).elim
  · exact (medium C hq h0 hpar hpos (Or.inr hn)).elim
  · exact hn

#print axioms only_maximum
end
end Zaremsky.CarrierThirtyTwo
