import ZaremskyQuarticRemainder

namespace Zaremsky.QuarticEvenSupport
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuarticCarrier Zaremsky.QuarticSpectrum Zaremsky.QuadraticWalsh
open Zaremsky.ResidualSamples

variable {F : Word → Int}

private theorem support_iff (C : Carrier F) (B : RankTwoPolar.Form C.H)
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
  simp only [AddMonoidHom.zero_apply,implies_true,if_true] at h0
  simp only [he,← h0] at h
  have Hχ : χ a.val (encode C.b).val ^ 2 = 1 := by
    rcases chi_cases a.val (encode C.b).val with hh|hh <;> rw [hh] <;> decide
  have h' : walsh (P C) a.val ^ 2 =
      if (probe (flat C) a.val).comp B.ker.subtype=0 then QuarticSpectrum.bias C^2 else 0 := by
    rw [P_walsh,mul_pow,Hχ,one_mul,h]
    rfl
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
  split at h' <;> rename_i hh
  · have hp := pow_pos (bias_pos C) 2
    exact iff_of_true (by intro hz; rw [hz,zero_pow (by decide)] at h'; omega) hh
  · exact iff_of_false (fun he => he (eq_zero_of_pow_eq_zero h')) hh

theorem support_signed (C : Carrier F) :
    (∑ a ∈ support C, parityPhase a.val) ≤ 128 := by
  classical
  obtain ⟨B,hB⟩ := C.hquad
  letI : Fintype B.ker := Fintype.ofFinite _
  have hphase (a : Label) : (∑ t : B.ker, χ a.val (encode (C.incl t.val)).val) =
      (if a ∈ support C then (Fintype.card B.ker : Int) else 0) := by
    have H (t : B.ker) : χ a.val (encode (C.incl t.val)).val =
        phase (((probe (flat C) a.val).comp B.ker.subtype) t) := by
      change sgn (dot a.val (encode (C.incl t.val)).val) =
        phase (toBit (dot a.val (encode (C.incl t.val)).val))
      cases dot a.val (encode (C.incl t.val)).val <;> decide
    simp_rw [H]
    simp only [phase_sum,support_iff C B hB a]
  have hsum : (Fintype.card B.ker : Int)*(∑ a ∈ support C, parityPhase a.val) =
      ∑ t : B.ker, walsh parityPhase (encode (C.incl t.val)).val := by
    calc
      _ = ∑ a : Label, parityPhase a.val * (∑ t : B.ker, χ a.val (encode (C.incl t.val)).val) := by
        simp only [hphase]
        rw [Finset.mul_sum]
        have H (a : Label) : parityPhase a.val * (if a ∈ support C then (Fintype.card B.ker : Int) else 0) =
            if a ∈ support C then (Fintype.card B.ker : Int)*parityPhase a.val else 0 := by
          split <;> simp [mul_comm]
        simp only [H,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        simp_rw [chi_symm _ (encode (C.incl t.val)).val]
        exact sum_labels (fun x => parityPhase x * χ (encode (C.incl t.val)).val x)
  have hbound : (∑ t : B.ker, walsh parityPhase (encode (C.incl t.val)).val) ≤
      (Fintype.card B.ker : Int)*128 := by
    calc
      _ ≤ ∑ _ : B.ker, (128:Int) := Finset.sum_le_sum (fun t _ => by
        have h := bent_parity (encode (C.incl t.val)).val (encode (C.incl t.val)).property
        change walsh parityPhase _ = 128 ∨ walsh parityPhase _ = -128 at h
        omega)
      _ = _ := by simp [nsmul_eq_mul]
  rw [← hsum] at hbound
  apply le_of_mul_le_mul_left hbound
  exact_mod_cast (Fintype.card_pos (α := B.ker))

theorem even_support (C : Carrier F) :
    2*((support C).filter (fun a => w a.val % 2=0)).card ≤ (support C).card+128 := by
  classical
  have h := support_signed C
  have hP (x : Label) : parityPhase x.val = 2*(if w x.val%2=0 then 1 else 0)-1 := by
    unfold parityPhase sgn
    split <;> simp_all
  simp only [hP,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one] at h
  omega

#print axioms even_support
end Zaremsky.QuarticEvenSupport
