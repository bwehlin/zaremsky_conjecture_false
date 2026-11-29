import ZaremskyQuadraticMaskSpectrum
import ZaremskyBentCorrection

namespace Zaremsky.MaskCorrection
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.QuadraticMaskSpectrum Zaremsky.TailProjection

def rawBias (Q : Quad 14) : Int := walsh (maskPhase Q) FlatRemoval.origin

def G (F : Word → Int) (x : Word) : Int :=
  F x - (if x = FlatRemoval.origin then 4 else 0)

def J (Q : Quad 14) (x : Word) : Int := -walsh (maskPhase Q) x

def L (F : Word → Int) (Q : Quad 14) (x : Word) : Int := 4096 * G F x - J Q x

private theorem walsh_scale (F : Word → Int) (k : Int) (a : Label) :
    walsh (fun x => k*F x) a.val = k*walsh F a.val := by
  change (labels.map (fun x => (k*F x)*χ a.val x)).sum = k*(labels.map (fun x => F x*χ a.val x)).sum
  rw [← sum_labels (fun x => (k*F x)*χ a.val x), ← sum_labels (fun x => F x*χ a.val x),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem walsh_G (F : Word → Int) (a : Label) :
    walsh (G F) a.val = walsh F a.val - 4 := by
  unfold G
  rw [walsh_sub _ _ _ a.property, walsh_spike _ FlatRemoval.origin_mem, FlatRemoval.chi_origin, Int.mul_one]

theorem walsh_J (Q : Quad 14) (a : Label) :
    walsh (J Q) a.val = -16384 * maskPhase Q a.val := by
  have h := walsh_scale (walsh (maskPhase Q)) (-1) a
  simp only [neg_one_mul, walsh_involution _ _ a.property] at h
  simp only [neg_mul] at h ⊢
  exact h

theorem masked_remainder (F : Word → Int) (Q : Quad 14) (a : Label) :
    walsh (L F Q) a.val = 4096 * (walsh F a.val - if Q.eval a.val % 2 = 1 then 8 else 0) := by
  unfold L
  rw [walsh_sub _ _ _ a.property,walsh_scale,walsh_G,walsh_J]
  unfold maskPhase
  rw [phase_odd]
  split <;> ring

theorem L_positive (F : Word → Int) (Q : Quad 14)
    (hn : ∀ x ∈ labels, 0 ≤ walsh F x)
    (hscale : ∀ x ∈ labels, walsh F x % 8 = 0)
    (hQ : ∀ x ∈ labels, (walsh F x / 8) % 2 = Q.eval x % 2) :
    ∀ x ∈ labels, 0 ≤ walsh (L F Q) x := by
  intro x hx
  have h := masked_remainder F Q ⟨x,hx⟩
  change walsh (L F Q) x = 4096 * (walsh F x - if Q.eval x % 2 = 1 then 8 else 0) at h
  rw [h]
  have h0 := hn x hx
  have hS := hscale x hx
  have hq := hQ x hx
  split <;> omega

theorem parity_G (F : Word → Int)
    (hpar : ∀ x ∈ labels, F x % 2 = w x % 2) :
    ∀ x ∈ labels, G F x % 2 = w x % 2 := by
  intro x hx
  have h := hpar x hx
  unfold G
  split <;> omega

theorem norm_G (F : Word → Int) (Q : Quad 14) (h0 : F FlatRemoval.origin = 6)
    (hn : ∀ x ∈ labels, 0 ≤ walsh (L F Q) x) :
    (∑ a : Label, |walsh (G F) a.val|) ≤ 98304 + 4 * rawBias Q := by
  have hL (a : Label) : walsh (L F Q) a.val = 4096*walsh (G F) a.val - walsh (J Q) a.val := by
    unfold L
    rw [walsh_sub _ _ _ a.property,walsh_scale]
  have hJ (a : Label) : |walsh (J Q) a.val| = 16384 := by
    rw [walsh_J]
    unfold maskPhase
    rw [phase_odd]
    split <;> decide
  have hPoint (a : Label) : 4096 * |walsh (G F) a.val| ≤ walsh (L F Q) a.val + 16384 := by
    have h := abs_add_le (walsh (L F Q) a.val) (walsh (J Q) a.val)
    rw [abs_of_nonneg (hn _ a.property),hJ,hL,sub_add_cancel,abs_mul] at h
    rw [hL]
    simpa using h
  have hh := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun a _ => hPoint a)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    TailProjection.nat_card_label] at hh
  have hMass := total_raw_mass_diagonal (L F Q)
  have H : (∑ a : Label, walsh (L F Q) a.val) = 16384 * (8192+rawBias Q) := by
    rw [sum_labels (walsh (L F Q))]
    change S labels (walsh (L F Q)) = _
    change S labels (walsh (L F Q)) = 16384 * L F Q FlatRemoval.origin at hMass
    rw [hMass]
    simp [L,G,J,rawBias,h0]
  rw [H] at hh
  norm_num at hh
  omega

theorem small_bias_impossible (F : Word → Int) (Q : Quad 14)
    (h0 : F FlatRemoval.origin = 6)
    (hpar : ∀ x ∈ labels, F x % 2 = w x % 2)
    (hpos : ∀ x ∈ labels, 0 ≤ walsh F x)
    (hscale : ∀ x ∈ labels, walsh F x % 8 = 0)
    (hQ : ∀ x ∈ labels, (walsh F x / 8) % 2 = Q.eval x % 2)
    (hbias : 0 < rawBias Q) (hsmall : rawBias Q ≤ 512) : False := by
  obtain ⟨B,_,hB⟩ := mask_three_level Q hbias
  have hR := L_positive F Q hpos hscale hQ
  have hN := norm_G F Q h0 hR
  apply BentCorrection.small_correction_impossible (G F) (L F Q) (J Q) 4096 (rawBias Q)
    (by decide) hbias.le (by omega)
    (by simp [G,h0]) (by simp [L,G,J,rawBias,h0]) hR _ _
    (parity_G F hpar) (by omega)
  · intro x hx
    have h := hB ⟨x,hx⟩
    change walsh (maskPhase Q) x ^ 2 = _ at h
    by_cases he : ∀ t ∈ QuadraticWalsh.radical B, probe TailContainer.full x t = 0
    · simp only [ite_eq_left he] at h
      change _ = rawBias Q ^ 2 at h
      have hm : (walsh (maskPhase Q) x - rawBias Q) *
          (walsh (maskPhase Q) x + rawBias Q) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hm with h | h <;> unfold J <;> omega
    · simp only [ite_eq_right he] at h
      have hz : walsh (maskPhase Q) x = 0 := by
        exact eq_zero_of_pow_eq_zero h
      simp [J,hz,hbias.le]
  · intro x _
    unfold L
    ring

#print axioms small_bias_impossible

end Zaremsky.MaskCorrection

namespace Zaremsky.MaskCorrection
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.QuadraticMaskSpectrum Zaremsky.TailProjection

theorem sq_or_zero (Q : Quad 14) (hp : 0 < rawBias Q) (a : Label) :
    a ∈ support Q → J Q a.val ^ 2 = rawBias Q ^ 2 := by
  intro hs
  obtain ⟨B,_,hB⟩ := mask_three_level Q hp
  have hh := hB a
  have hne : walsh (maskPhase Q) a.val ≠ 0 := (Finset.mem_filter.mp hs).2
  by_cases he : ∀ t ∈ QuadraticWalsh.radical B, probe TailContainer.full a.val t = 0
  · rw [ite_eq_left he] at hh
    simpa [J,rawBias] using hh
  · rw [ite_eq_right he] at hh
    exact False.elim (hne (eq_zero_of_pow_eq_zero hh))

theorem J_bound (Q : Quad 14) (hp : 0 < rawBias Q) (a : Label) :
    -rawBias Q ≤ J Q a.val ∧ J Q a.val ≤ rawBias Q := by
  by_cases hs : a ∈ support Q
  · have h := sq_or_zero Q hp a hs
    have hm : (J Q a.val - rawBias Q) * (J Q a.val + rawBias Q) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hm with h | h <;> omega
  · have h : walsh (maskPhase Q) a.val = 0 := by
      by_cases h : walsh (maskPhase Q) a.val = 0
      · exact h
      · exact False.elim (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    simp [J,h,hp.le]

theorem G_origin (F : Word → Int) (h0 : F FlatRemoval.origin = 6) :
    G F FlatRemoval.origin = 2 := by simp [G,h0]

theorem L_origin (F : Word → Int) (Q : Quad 14) (h0 : F FlatRemoval.origin = 6) :
    L F Q FlatRemoval.origin = 8192 + rawBias Q := by simp [L,G,J,h0,rawBias]

/-- The three middle biases all admit a nonzero even test off the
correction support, using only the global signed energy estimate. -/
theorem middle_even_test (F : Word → Int) (Q : Quad 14)
    (h0 : F FlatRemoval.origin = 6)
    (hpar : ∀ x ∈ labels, F x % 2 = w x % 2)
    (hR : ∀ x ∈ labels, 0 ≤ walsh (L F Q) x)
    (hb : rawBias Q = 1024 ∨ rawBias Q = 2048 ∨ rawBias Q = 4096) :
    ∃ t : Label, t ∉ support Q ∧ w t.val % 2 = 0 ∧ (G F t.val = 2 ∨ G F t.val = -2) := by
  classical
  let s := rawBias Q
  let D := if s = 4096 then (16:Int) else 4
  have hs : 0 < s ∧ s ≤ 4096 := by change _ at hb; omega
  have Hcard : D * ((support Q).card:Int) ≤ 1024 := by
    have h := support_energy Q hs.1
    change _ * s^2 = _ at h
    change s = 1024 ∨ s = 2048 ∨ s = 4096 at hb
    generalize ((support Q).card : Int) = m at h ⊢
    rcases hb with hb | hb | hb <;> dsimp [D] <;> rw [hb] at h ⊢ <;> norm_num at h ⊢ <;> omega
  have hb_even (a : Label) (he : w a.val % 2 = 0) : G F a.val ^ 2 ≤ D := by
    have hP := pd_bound_at_diagonal (L F Q) hR _ a.property
    change -L F Q FlatRemoval.origin ≤ L F Q a.val ∧
      L F Q a.val ≤ L F Q FlatRemoval.origin at hP
    rw [L_origin F Q h0] at hP
    have hj := J_bound Q hs.1 a
    have hpar' := parity_G F hpar a.val a.property
    have hx : 4096 * G F a.val = L F Q a.val + J Q a.val := by unfold L; ring
    by_cases hb' : s = 4096
    · have hdom : -4 ≤ G F a.val ∧ G F a.val ≤ 4 := by omega
      have h' := mul_nonneg (show 0 ≤ 4-G F a.val by omega) (show 0 ≤ 4+G F a.val by omega)
      simp only [D,hb',ite_true]
      nlinarith only [h']
    · have hs' : s ≤ 2048 := by change s = 1024 ∨ s = 2048 ∨ s = 4096 at hb; omega
      have hdom : -2 ≤ G F a.val ∧ G F a.val ≤ 2 := by omega
      have h' := mul_nonneg (show 0 ≤ 2-G F a.val by omega) (show 0 ≤ 2+G F a.val by omega)
      simp only [D,hb',ite_false]
      nlinarith only [h']
  by_cases ht : ∃ t : Label, t ∉ support Q ∧ w t.val % 2 = 0 ∧ (G F t.val = 2 ∨ G F t.val = -2)
  · exact ht
  exfalso
  have hoff (a : Label) (hx : a ∉ support Q) (he : w a.val % 2 = 0) : G F a.val = 0 := by
    have hW : walsh (maskPhase Q) a.val = 0 := by
      by_cases hh : walsh (maskPhase Q) a.val = 0
      · exact hh
      · exact False.elim (hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    have hP := pd_bound_at_diagonal (L F Q) hR _ a.property
    change -L F Q FlatRemoval.origin ≤ L F Q a.val ∧
      L F Q a.val ≤ L F Q FlatRemoval.origin at hP
    rw [L_origin F Q h0] at hP
    unfold L J at hP
    rw [hW] at hP
    have h := parity_G F hpar a.val a.property
    have hn : ¬ (G F a.val = 2 ∨ G F a.val = -2) := fun h => ht ⟨a,hx,he,h⟩
    omega
  have hPoint (a : Label) : parityPhase a.val * G F a.val ^ 2 ≤
      (if a ∈ support Q then D else 0) - qbit (bits a.val) := by
    have hqa := w_mod_eq_qbit a.val
    rw [parityPhase_as_qbit]
    have hq : qbit (bits a.val) = 0 ∨ qbit (bits a.val) = 1 := by unfold qbit; split <;> simp
    rcases hq with hq | hq
    · have h := hb_even a (hqa.trans hq)
      by_cases he : a ∈ support Q
      · simpa [he,hq] using h
      · simp [he,hq,hoff a he (hqa.trans hq)]
    · have h := parity_G F hpar a.val a.property
      have hn : G F a.val ≠ 0 := by omega
      have h2 : (1:Int) ≤ G F a.val ^ 2 := by
        rcases lt_or_gt_of_ne hn with h | h
        · have h' := mul_nonneg (show 0 ≤ -G F a.val-1 by omega) (show 0 ≤ -G F a.val+1 by omega)
          nlinarith only [h']
        · have h' := mul_nonneg (show 0 ≤ G F a.val-1 by omega) (show 0 ≤ G F a.val+1 by omega)
          nlinarith only [h']
      have hD : 0 ≤ D := by dsimp [D]; split <;> decide
      rw [hq]
      by_cases he : a ∈ support Q
      · rw [ite_eq_left he]
        linarith only [h2,hD]
      · rw [ite_eq_right he]
        linarith only [h2]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun a _ => hPoint a)
  simp only [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  have hfilter : Finset.univ.filter (fun a => a ∈ support Q) = support Q := by ext; simp
  rw [hfilter,mul_comm ((support Q).card:Int) D] at hsum
  have hOdd : 8128 ≤ ∑ a : Label, qbit (bits a.val) := by
    rw [sum_labels (fun a => qbit (bits a))]
    exact odd_count_at_least_8128
  have hHi : (∑ x : Label, parityPhase x.val * (G F x.val)^2) ≤ -7104 := by omega
  let N := ∑ a : Label, |walsh (G F) a.val|
  have hN : N ≤ 114688 := by
    have h := norm_G F Q h0 hR
    change N ≤ 98304+4*s at h
    omega
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp := mul_nonneg (sub_nonneg.mpr hN) (show 0 ≤ 114688+N by omega)
  have he := BentCorrection.signed_bent_energy (G F)
  change -(128*N^2) ≤ _ at he
  nlinarith only [he,hHi,hp]

#print axioms middle_even_test

end Zaremsky.MaskCorrection
