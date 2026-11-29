import ZaremskyDenominatorEleven
import ZaremskyLargeBias
import ZaremskyMiddleBias

namespace Zaremsky.ExcludeEleven
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.QuadraticMaskSpectrum
open Zaremsky.MaskCorrection

/-- At diagonal six the raw spectrum is divisible by sixteen, so the
least normalized dyadic denominator is at most 2^10. -/
theorem candidate_raw_divisible_sixteen (f : Word → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    ∀ a ∈ labels, walsh f a % 16 = 0 := by
  classical
  rcases DenominatorEleven.candidate_branch f h0 hpar hcap hpos with h | ⟨q,hq,hm,hM⟩
  · exact h
  exfalso
  have hW : (Finset.univ.filter (fun a : Label => q.eval a.val % 2 = 1)) =
      Finset.univ.filter (fun a : Label => (walsh f a.val / 8) % 2 = 1) := by
    ext a
    simp [hq a.val a.property]
  have hb := zero_bias q
  change rawBias q = _ at hb
  rw [hW] at hb
  have hB : 0 < rawBias q ∧ rawBias q ≤ 8192 := by omega
  have h8 := SparseBaseline.candidate_raw_divisible_eight f h0 hpar hcap hpos
  have h := bias_range q hB.1 hB.2
  change rawBias q ≤ 512 ∨ rawBias q = 1024 ∨ rawBias q = 2048 ∨
    rawBias q = 4096 ∨ rawBias q = 8192 at h
  rcases h with hs | hs | hs | hs | hs
  · exact small_bias_impossible f q h0 hpar hpos h8 hq hB.1 hs
  · exact MiddleBias.middle_bias_impossible f q h0 hpar hpos h8 hq (Or.inl hs)
  · exact MiddleBias.middle_bias_impossible f q h0 hpar hpos h8 hq (Or.inr (Or.inl hs))
  · exact MiddleBias.middle_bias_impossible f q h0 hpar hpos h8 hq (Or.inr (Or.inr hs))
  · exact LargeBias.largest_bias_impossible f q h0 hpar hcap hpos h8 hq hs

#print axioms candidate_raw_divisible_sixteen
end Zaremsky.ExcludeEleven
