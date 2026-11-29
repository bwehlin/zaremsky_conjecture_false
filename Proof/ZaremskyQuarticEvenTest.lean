import ZaremskyQuarticEvenSupport

namespace Zaremsky.QuarticEvenTest
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples
open Zaremsky.QuadraticMaskSpectrum Zaremsky.MaskCorrection Zaremsky.TailProjection

theorem even_test (G L J : Word → Int) (s : Int) (H : Finset Label)
    (hb : s=1024 ∨ s=2048 ∨ s=4096)
    (hH : if s=4096 then (H.filter (fun a => w a.val%2=0)).card ≤ 64
      else if s=2048 then (H.filter (fun a => w a.val%2=0)).card ≤ 256
      else (H.filter (fun a => w a.val%2=0)).card ≤ 576)
    (hN : Zaremsky.WalshNorm.rawNorm G ≤ 98304+4*s)
    (hL0 : L FlatRemoval.origin = 8192+s)
    (hR : ∀ a ∈ labels, 0 ≤ walsh L a)
    (hdecomp : ∀ a ∈ labels, 4096 * G a = L a+J a)
    (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (hJ : ∀ a : Label, -s ≤ J a.val ∧ J a.val ≤ s)
    (hOff : ∀ a : Label, a ∉ H → J a.val = 0) :
    ∃ t : Label, t ∉ H ∧ w t.val % 2 = 0 ∧ (G t.val=2 ∨ G t.val= -2) := by
  classical
  let D := if s=4096 then (16:Int) else 4
  have hs : 0 < s ∧ s ≤ 4096 := by omega
  have hb_even (a : Label) (he : w a.val % 2 = 0) : G a.val ^ 2 ≤ D := by
    have hP := pd_bound_at_diagonal (L) hR _ a.property
    change -L FlatRemoval.origin ≤ L a.val ∧
      L a.val ≤ L FlatRemoval.origin at hP
    rw [hL0] at hP
    have hj := hJ a
    have hpar' := hpar a.val a.property
    have hx : 4096 * G a.val = L a.val + J a.val := hdecomp a.val a.property
    by_cases hb' : s = 4096
    · have hdom : -4 ≤ G a.val ∧ G a.val ≤ 4 := by omega
      have h' := mul_nonneg (show 0 ≤ 4-G a.val by omega) (show 0 ≤ 4+G a.val by omega)
      simp only [D,hb',ite_true]
      nlinarith only [h']
    · have hs' : s ≤ 2048 := by omega
      have hdom : -2 ≤ G a.val ∧ G a.val ≤ 2 := by omega
      have h' := mul_nonneg (show 0 ≤ 2-G a.val by omega) (show 0 ≤ 2+G a.val by omega)
      simp only [D,hb',ite_false]
      nlinarith only [h']
  by_cases ht : ∃ t : Label, t ∉ H ∧ w t.val % 2 = 0 ∧ (G t.val = 2 ∨ G t.val = -2)
  · exact ht
  exfalso
  have hoff (a : Label) (hx : a ∉ H) (he : w a.val % 2 = 0) : G a.val = 0 := by
    have hP := pd_bound_at_diagonal (L) hR _ a.property
    change -L FlatRemoval.origin ≤ L a.val ∧
      L a.val ≤ L FlatRemoval.origin at hP
    rw [hL0] at hP
    have hD := hdecomp a.val a.property
    rw [hOff a hx,add_zero] at hD
    have h := hpar a.val a.property
    have hn : ¬ (G a.val = 2 ∨ G a.val = -2) := fun h => ht ⟨a,hx,he,h⟩
    omega
  let E := H.filter (fun a => w a.val%2=0)
  have hPoint (a : Label) : parityPhase a.val * G a.val ^ 2 ≤
      (if a ∈ E then D else 0) - qbit (bits a.val) := by
    have hqa := w_mod_eq_qbit a.val
    rw [parityPhase_as_qbit]
    have hq : qbit (bits a.val) = 0 ∨ qbit (bits a.val) = 1 := by unfold qbit; split <;> simp
    rcases hq with hq | hq
    · have h := hb_even a (hqa.trans hq)
      by_cases he : a ∈ H
      · have hE : a ∈ E := Finset.mem_filter.mpr ⟨he,hqa.trans hq⟩
        simpa only [ite_eq_left hE,hq,mul_zero,sub_zero,one_mul] using h
      · simp [E,he,hq,hoff a he (hqa.trans hq)]
    · have h := hpar a.val a.property
      have hn : G a.val ≠ 0 := by omega
      have h2 : (1:Int) ≤ G a.val ^ 2 := by
        rcases lt_or_gt_of_ne hn with h | h
        · have h' := mul_nonneg (show 0 ≤ -G a.val-1 by omega) (show 0 ≤ -G a.val+1 by omega)
          nlinarith only [h']
        · have h' := mul_nonneg (show 0 ≤ G a.val-1 by omega) (show 0 ≤ G a.val+1 by omega)
          nlinarith only [h']
      rw [hq]
      have hnE : a ∉ E := by simp [E,hqa,hq]
      rw [ite_eq_right hnE]
      linarith only [h2]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun a _ => hPoint a)
  simp only [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  have hfilter : Finset.univ.filter (fun a => a ∈ E) = E := by ext; simp
  rw [hfilter,mul_comm (E.card:Int) D] at hsum
  have hOdd : 8128 ≤ ∑ a : Label, qbit (bits a.val) := by
    rw [sum_labels (fun a => qbit (bits a))]
    exact odd_count_at_least_8128
  let N := Zaremsky.WalshNorm.rawNorm G
  have hN0 : 0 ≤ N := Zaremsky.WalshNorm.norm_nonneg G
  have he := BentCorrection.signed_bent_energy G
  change -(128*N^2) ≤ _ at he
  change N ≤ 98304+4*s at hN
  rcases hb with ht | ht | ht
  · have heven : E.card ≤ 576 := by simpa [ht,E] using hH
    simp only [D,ht,show (1024:Int)≠4096 by decide,ite_false] at hsum
    have he' : (∑ x : Label, parityPhase x.val * (G x.val)^2) ≤ -5824 := by omega
    have hcap : N ≤ 102400 := by omega
    have hp := mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ 102400+N by omega)
    nlinarith only [he,he',hp]
  · have heven : E.card ≤ 256 := by simpa [ht,E] using hH
    simp only [D,ht,show (2048:Int)≠4096 by decide,ite_false] at hsum
    have he' : (∑ x : Label, parityPhase x.val * (G x.val)^2) ≤ -7104 := by omega
    have hcap : N ≤ 106496 := by omega
    have hp := mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ 106496+N by omega)
    nlinarith only [he,he',hp]
  · have heven : E.card ≤ 64 := by simpa [ht,E] using hH
    simp only [D,ht,ite_true] at hsum
    have he' : (∑ x : Label, parityPhase x.val * (G x.val)^2) ≤ -7104 := by omega
    have hcap : N ≤ 114688 := by omega
    have hp := mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ 114688+N by omega)
    nlinarith only [he,he',hp]

#print axioms even_test
end Zaremsky.QuarticEvenTest
