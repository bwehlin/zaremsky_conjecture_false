import ZaremskyRoundedSpectrum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Zaremsky.WeightedBent
open scoped BigOperators

variable {T : Type*} [Fintype T] [AddCommGroup T]

def transform (B : T → T → ℚ) (a : T → ℚ) (y : T) : ℚ := ∑ x, a x*B x y
def correlation (theta : T → ℚ) (a : T → ℚ) : ℚ := ∑ x, ∑ y, a x*a y*theta (x+y)

omit [AddCommGroup T] in
private theorem sum_abs_le (f : T → ℚ) :
    |∑ x, f x|≤∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _

omit [AddCommGroup T] in
private theorem weighted_cs (a f : T → ℚ) (ha : ∀ x, 0≤a x) :
    (∑ x, a x*f x)^2 ≤ (∑ x,a x)*(∑ x,a x*f x^2) := by
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun x _ => ha x) (fun x _ => mul_nonneg (ha x) (sq_nonneg (f x)))
    (fun x _ => le_of_eq (by ring))

/-- The second bend: polarization and one weighted Cauchy–Schwarz turn
the correlation of a signed spectrum into a weighted positive transform. -/
theorem correlation_sq (theta : T → ℚ) (B : T → T → ℚ) (e : ℚ) (a : T → ℚ)
    (he : e^2=1) (hθ : ∀ x, (theta x)^2=1)
    (hPol : ∀ x y, theta (x+y)=e*theta x*theta y*B x y)
    (hB : ∀ x y z, B x y*B x z=B x (y+z)) :
    correlation theta a ^ 2 ≤ (∑ x, |a x|) *
      (∑ y, ∑ z, |a y| * |a z| * |transform B (fun x => |a x|) (y+z)|) := by
  let s (x : T) : ℚ := if 0≤a x then 1 else -1
  have hs (x : T) : s x^2=1 := by unfold s; split <;> norm_num
  have ha (x : T) : a x=|a x| * s x := by
    unfold s
    by_cases h : 0≤a x
    · simp [h,abs_of_nonneg h]
    · simp [h,abs_of_nonpos (le_of_not_ge h)]
  let inner (x : T) := ∑ y, a y*theta y*B x y
  have hCorr : correlation theta a = e*∑ x, |a x| * (s x*theta x*inner x) := by
    unfold correlation inner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    conv_lhs => rw [hPol,ha x]
    ring
  have h₁ := weighted_cs (fun x => |a x|) (fun x => s x*theta x*inner x) (fun x => abs_nonneg _)
  rw [hCorr,mul_pow,he,one_mul]
  simp only [mul_pow,hs,hθ,one_mul] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  have hExpand :
      (∑ x, |a x| *inner x^2) =
      ∑ y, ∑ z, a y*a z*theta y*theta z*transform B (fun x => |a x|) (y+z) := by
    have hh (x : T) : |a x| *inner x^2 =
        ∑ y, ∑ z, (a y*a z*theta y*theta z)*(|a x| *B x (y+z)) := by
      unfold inner
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      rw [← hB]
      ring
    simp only [hh]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,transform]
  rw [hExpand]
  apply Finset.sum_le_sum
  intro y _
  apply Finset.sum_le_sum
  intro z _
  have hA (x : T) : |theta x|=1 := by
    have H := hθ x
    have he : (theta x-1)*(theta x+1)=0 := by linear_combination H
    rcases mul_eq_zero.mp he with h|h
    · rw [show theta x=1 by linarith]; norm_num
    · rw [show theta x= -1 by linarith]; norm_num
  have h := le_abs_self (a y*a z*theta y*theta z*transform B (fun x => |a x|) (y+z))
  simpa only [abs_mul,hA,mul_one] using h

omit [AddCommGroup T] in
private theorem transform_diff_bound (B : T → T → ℚ) (a b : T → ℚ)
    (hB : ∀ x y, |B x y|=1) (v : T) :
    |transform B a v-transform B b v|≤∑ x, |a x-b x| := by
  unfold transform
  rw [← Finset.sum_sub_distrib]
  apply (sum_abs_le _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul,abs_mul,hB,mul_one]

omit [AddCommGroup T] in
theorem abs_transform_bound (B : T → T → ℚ) (a : T → ℚ)
    (hB : ∀ x y, |B x y|=1) (v : T) :
    |transform B a v|≤∑ x, |a x| := by
  unfold transform
  apply (sum_abs_le _).trans
  simp only [abs_mul,hB,mul_one,le_refl]

def positivePart (a : ℚ) : ℚ := max a 0

theorem weighted_perturbation (B : T → T → ℚ) (nu sigma : T → ℚ)
    (hB : ∀ x y, |B x y|=1) (hn : ∀ x, 0≤nu x) (hs : ∀ x, 0≤sigma x)
    (hMass : ∑ x, nu x=6) :
    let D := ∑ x, sigma x
    let E := ∑ x, positivePart (sigma x-nu x)
    (∑ x, ∑ y, sigma x*sigma y*|transform B sigma (x+y)|) ≤
      (∑ x, ∑ y, nu x*nu y*|transform B nu (x+y)|) +
        6*(12*E+E^2) + D^2*(6-D+2*E) := by
  dsimp only
  let D := ∑ x, sigma x
  let ec (x : T) := positivePart (sigma x-nu x)
  let E := ∑ x, ec x
  have hE (x : T) : 0≤ec x := le_max_right _ _
  have hDom (x : T) : sigma x≤nu x+ec x := by
    have h := le_max_left (sigma x-nu x) 0
    dsimp [ec,positivePart]
    linarith
  have hDist : (∑ x, |sigma x-nu x|)=6-D+2*E := by
    have he (x : T) : |sigma x-nu x|=nu x-sigma x+2*ec x := by
      unfold ec positivePart
      by_cases h : 0≤sigma x-nu x
      · rw [abs_of_nonneg h,max_eq_left h]; ring
      · have h' : sigma x-nu x≤0 := le_of_not_ge h
        rw [abs_of_nonpos h',max_eq_right h']; ring
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hMass,D,E]
  have hKernel (x y : T) :
      |transform B sigma (x+y)|≤|transform B nu (x+y)|+(6-D+2*E) := by
    have h := transform_diff_bound B sigma nu hB (x+y)
    rw [hDist] at h
    have he := (abs_sub_abs_le_abs_sub (transform B sigma (x+y)) (transform B nu (x+y))).trans h
    linarith only [he]
  have hkernel6 (v : T) : |transform B nu v|≤6 := by
    have he := abs_transform_bound B nu hB v
    simpa only [abs_of_nonneg (hn _),hMass] using he
  have hPair (x y : T) :
      sigma x*sigma y*|transform B sigma (x+y)| ≤
        nu x*nu y*|transform B nu (x+y)| +
          6*(nu x*ec y+ec x*nu y+ec x*ec y) + sigma x*sigma y*(6-D+2*E) := by
    have hsxy := mul_nonneg (hs x) (hs y)
    have hnXY := mul_nonneg (hn x) (hn y)
    have hdom := mul_le_mul (hDom x) (hDom y) (hs y) (add_nonneg (hn x) (hE x))
    have ha := mul_le_mul_of_nonneg_left (hKernel x y) hsxy
    have hb := mul_le_mul_of_nonneg_right hdom (abs_nonneg (transform B nu (x+y)))
    have hP : 0≤nu x*ec y+ec x*nu y+ec x*ec y :=
      add_nonneg (add_nonneg (mul_nonneg (hn x) (hE y)) (mul_nonneg (hE x) (hn y)))
        (mul_nonneg (hE x) (hE y))
    have hm := mul_le_mul_of_nonneg_left (hkernel6 (x+y)) hP
    nlinarith only [ha,hb,hm]
  have hh :
      (∑ x, ∑ y, (nu x*ec y+ec x*nu y+ec x*ec y)) = 12*E+E^2 := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,hMass,E]
    ring
  -- All products in the added error separate into products of one-variable sums.
  have he₁ : (∑ x, ∑ y, 6*(nu x*ec y+ec x*nu y+ec x*ec y))=6*(12*E+E^2) := by
    simp only [← Finset.mul_sum]
    rw [hh]
  have he₂ : (∑ x, ∑ y, sigma x*sigma y*(6-D+2*E))=D^2*(6-D+2*E) := by
    simp only [← Finset.sum_mul,← Finset.mul_sum,D]
    ring
  have hS := Finset.sum_le_sum (s:=Finset.univ)
    (fun x _ => Finset.sum_le_sum (s:=Finset.univ) (fun y _ => hPair x y))
  simp only [Finset.sum_add_distrib] at hS
  rw [he₁,he₂] at hS
  exact hS


/-- Numeric consequence of the rounded spectrum bounds; only the bound
on the original positive transform is assumed here. -/
theorem rounded_correlation_bound (theta : T → ℚ) (B : T → T → ℚ) (e : ℚ)
    (a nu : T → ℚ) (he : e^2=1) (hθ : ∀ x, (theta x)^2=1)
    (hPol : ∀ x y, theta (x+y)=e*theta x*theta y*B x y)
    (hB : ∀ x y z, B x y*B x z=B x (y+z)) (hχ : ∀ x y, |B x y|=1)
    (hn : ∀ x, 0≤nu x) (hMass : ∑ x, nu x=6)
    (hD : ∑ x, |a x|≤6)
    (hE : ∑ x, positivePart (|a x|-nu x)≤1/8)
    (hBase : (∑ x, ∑ y, nu x*nu y*|transform B nu (x+y)|)≤36*161/48) :
    |correlation theta a|<31 := by
  let D : ℚ := ∑ x, |a x|
  let E : ℚ := ∑ x, positivePart (|a x|-nu x)
  have hD0 : 0≤D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hE0 : 0≤E := Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have hb : ∀ x, |theta x|=1 := by
    intro x
    have he : |theta x|^2=1 := by simpa only [sq_abs] using hθ x
    nlinarith [abs_nonneg (theta x)]
  by_cases hsmall : D≤11/2
  · have hc : |correlation theta a|≤D^2 := by
      unfold correlation
      apply (sum_abs_le _).trans
      have h (x : T) : |∑ y, a x*a y*theta (x+y)|≤|a x| *D := by
        apply (sum_abs_le _).trans
        simp only [abs_mul,hb,mul_one,← Finset.mul_sum,D,le_refl]
      have hh := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
      rw [← Finset.sum_mul] at hh
      exact hh.trans_eq (by change D*D=D^2; ring)
    have hd := mul_nonneg (show 0≤11/2-D by linarith) (show 0≤11/2+D by linarith)
    nlinarith only [hc,hd]
  · have hDist : 0≤6-D+2*E ∧ 6-D+2*E≤3/4 := by
      change D≤6 at hD
      change E≤1/8 at hE
      constructor <;> linarith
    have hDsq : D^2≤36 := by
      change D≤6 at hD
      nlinarith [mul_nonneg (show 0≤6-D by linarith) (show 0≤6+D by linarith)]
    have hEsq : E^2≤(1:ℚ)/64 := by
      change E≤1/8 at hE
      nlinarith [mul_nonneg (show 0≤1/8-E by linarith) (show 0≤1/8+E by linarith)]
    have hDist' := mul_le_mul hDsq hDist.2 hDist.1 (by decide : (0:ℚ)≤36)
    let G := ∑ x, ∑ y, |a x| * |a y| * |transform B (fun z => |a z|) (x+y)|
    have hbound := weighted_perturbation B nu (fun x => |a x|) hχ hn (fun _ => abs_nonneg _) hMass
    change G≤_+6*(12*E+E^2)+D^2*(6-D+2*E) at hbound
    have hG : G≤36*161/48+6*(12/8+1/64)+36*(3/4) := by
      change E≤1/8 at hE
      linarith only [hBase,hbound,hE,hEsq,hDist']
    have hC := correlation_sq theta B e a he hθ hPol hB
    change correlation theta a ^2≤D*G at hC
    have hDC := mul_le_mul hD hG (Finset.sum_nonneg (fun x _ =>
      Finset.sum_nonneg (fun y _ => mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_nonneg _)))) (by decide : (0:ℚ)≤6)
    have hC₂ := hC.trans hDC
    rw [← sq_abs] at hC₂
    by_contra! hm
    have he := mul_nonneg (show 0≤|correlation theta a|-31 by linarith)
      (show 0≤|correlation theta a|+31 by linarith)
    nlinarith only [hC₂,he]

#print axioms correlation_sq
#print axioms weighted_perturbation
#print axioms rounded_correlation_bound
end Zaremsky.WeightedBent
