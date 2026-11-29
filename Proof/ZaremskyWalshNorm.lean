import ZaremskyBentCorrection
import ZaremskyTailProjection

namespace Zaremsky.WalshNorm
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples

noncomputable def rawNorm (f : Word → Int) : Int := ∑ a : Label, |walsh f a.val|

theorem walsh_sum (f : Word → Int) (x : Word) :
    walsh f x = ∑ a : Label, f a.val * χ x a.val := by
  symm
  exact sum_labels (fun a => f a * χ x a)

theorem inverse_sum (f : Word → Int) (x : Label) :
    (∑ a : Label, walsh f a.val * χ x.val a.val) = 16384 * f x.val := by
  rw [← walsh_sum,walsh_involution f _ x.property]

theorem scale (f : Word → Int) (k : Int) (a : Word) :
    walsh (fun x => k*f x) a = k*walsh f a := by
  simp only [walsh_sum,Finset.mul_sum,mul_assoc]

theorem norm_scale (f : Word → Int) (k : Int) :
    rawNorm (fun x => k*f x) = |k| * rawNorm f := by
  unfold rawNorm
  simp only [scale,abs_mul,Finset.mul_sum]

theorem walsh_congr {f g : Word → Int} (he : ∀ x : Label, f x.val = g x.val) (a : Word) :
    walsh f a = walsh g a := by
  simp only [walsh_sum,he]

theorem norm_congr {f g : Word → Int} (he : ∀ x : Label, f x.val = g x.val) :
    rawNorm f = rawNorm g := by
  unfold rawNorm
  simp only [walsh_congr he]

theorem norm_add (f g : Word → Int) :
    rawNorm (fun x => f x+g x) ≤ rawNorm f+rawNorm g := by
  unfold rawNorm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [walsh_add _ _ _ a.property]
  exact abs_add_le _ _

private theorem char_mul_shift (a y x : Label) :
    χ a.val x.val * χ y.val x.val = χ (xorEquiv y a).val x.val := by
  change _ = χ (xorWord a.val y.val) x.val
  rw [← chi_xorWord _ _ _ ((mem_words_length a.property).trans (mem_words_length y.property).symm)]

/-- Exact integral convolution formula; the factor 16384 normalizes the
unnormalized transform. -/
theorem convolution (f g : Word → Int) (a : Label) :
    16384 * walsh (fun x => f x * g x) a.val =
      ∑ y : Label, walsh f y.val * walsh g (xorEquiv y a).val := by
  simp only [walsh_sum (fun x => f x * g x),Finset.mul_sum]
  have h (x : Label) :
      16384*(f x.val*g x.val*χ a.val x.val) =
        ∑ y : Label, walsh f y.val * (g x.val*χ (xorEquiv y a).val x.val) := by
    simp only [← char_mul_shift]
    calc
      _ = (∑ y : Label, walsh f y.val * χ x.val y.val) * (g x.val * χ a.val x.val) := by
        rw [inverse_sum]
        ring
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        rw [chi_symm y.val x.val]
        ring
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum,← walsh_sum]

theorem norm_mul (f g : Word → Int) :
    16384 * rawNorm (fun x => f x*g x) ≤ rawNorm f * rawNorm g := by
  unfold rawNorm
  rw [Finset.mul_sum]
  have h (a : Label) : 16384 * |walsh (fun x => f x*g x) a.val| ≤
      ∑ y : Label, |walsh f y.val| * |walsh g (xorEquiv y a).val| := by
    rw [← abs_of_pos (show (0:Int)<16384 by decide), ← abs_mul,convolution]
    simp only [← abs_mul]
    exact Finset.abs_sum_le_sum_abs _ _
  have hn (y : Label) :
      (∑ a : Label, |walsh g (xorEquiv y a).val|) = ∑ a : Label, |walsh g a.val| :=
    Fintype.sum_equiv (xorEquiv y) _ _ (fun _ => rfl)
  apply (Finset.sum_le_sum (fun a _ => h a)).trans
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro y _
  rw [← Finset.mul_sum,hn]

theorem point_bound (f : Word → Int) (x : Label) : 16384 * |f x.val| ≤ rawNorm f := by
  rw [← abs_of_pos (show (0:Int)<16384 by decide),← abs_mul,← inverse_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rcases chi_cases x.val a.val with h|h <;> simp [h,abs_mul]

theorem norm_nonneg (f : Word → Int) : 0 ≤ rawNorm f := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem norm_spike (x : Label) (k : Int) :
    rawNorm (fun y => if y=x.val then k else 0) = 16384 * |k| := by
  have h (a : Label) :
      |walsh (fun y => if y=x.val then k else 0) a.val| = |k| := by
    rw [walsh_spike x.val x.property]
    rcases chi_cases a.val x.val with h|h <;> simp [h,abs_mul]
  simp only [rawNorm,h,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Zaremsky.TailProjection.nat_card_label]
  rfl

theorem norm_const (k : Int) : rawNorm (fun _ => k) = 16384 * |k| := by
  let o : Label := ⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩
  have h (a : Label) : walsh (fun _ => k) a.val =
      walsh (walsh (fun y => if y=o.val then k else 0)) a.val := by
    apply walsh_congr
    intro x
    rw [walsh_spike o.val o.property,FlatRemoval.chi_origin,mul_one]
  classical
  have hn (a : Label) :
      |walsh (fun _ => k) a.val| = if a=o then 16384 * |k| else 0 := by
    rw [h,walsh_involution _ _ a.property]
    by_cases ha : a=o
    · subst a
      simp [abs_mul]
    · have he : a.val ≠ o.val := fun h => ha (Subtype.ext h)
      simp [ha,he]
  simp only [rawNorm,hn,Finset.sum_ite_eq',Finset.mem_univ,if_true]

#print axioms norm_mul
end Zaremsky.WalshNorm
