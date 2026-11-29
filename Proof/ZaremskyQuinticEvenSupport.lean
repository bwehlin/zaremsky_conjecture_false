import ZaremskyQuinticRemainder

namespace Zaremsky.QuinticEvenSupport
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuinticHyperplane Zaremsky.QuinticSpectrum Zaremsky.QuadraticWalsh
open Zaremsky.ResidualSamples

variable {F : Word → Int}

theorem support_iff (C : QuadraticShape F) (B : RankTwoPolar.Form C.H)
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
      if (probe (flat C) a.val).comp B.ker.subtype=0 then QuinticSpectrum.bias C^2 else 0 := by
    rw [P_walsh,mul_pow,Hχ,one_mul,h]
    rfl
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
  split at h' <;> rename_i hh
  · have hp := pow_pos (bias_pos C) 2
    exact iff_of_true (by intro hz; rw [hz,zero_pow (by decide)] at h'; omega) hh
  · exact iff_of_false (fun he => he (eq_zero_of_pow_eq_zero h')) hh

#print axioms support_iff
end Zaremsky.QuinticEvenSupport
