import ZaremskyWeightedBase

namespace Zaremsky.QuadraticEnergy
open scoped BigOperators
open Zaremsky.WeightedBent

variable {T : Type*} [AddCommGroup T] [Fintype T]
noncomputable section
local instance (priority := low) (A : Type*) : DecidableEq A := Classical.decEq A

/-- A quadratic phase is its own dual, up to one constant scale, when
the spectrum uses the nondegenerate polar pairing as coordinates. -/
theorem phase_dual (B : T → T → ℚ) (p : T → ℚ) (e : ℚ)
    (he : e^2=1) (hp : ∀ x, p x^2=1)
    (hPol : ∀ x y, p (x+y)=e*p x*p y*B x y) (t : T) :
    transform B p t = (e*(∑ x,p x))*p t := by
  unfold transform
  have h (x : T) : p x*B x t=(e*p t)*p (x+t) := by
    rw [hPol]
    calc
      _ = (e^2*p t^2)*(p x*B x t) := by rw [he,hp,one_mul,one_mul]
      _ = _ := by ring
  simp only [h,← Finset.mul_sum]
  have he := Fintype.sum_equiv (Equiv.addRight t) (fun x => p (x+t)) p (fun _ => rfl)
  rw [he]
  ring

theorem indicator_orthogonal (B : T → T → ℚ)
    (hSym : ∀ x y, B x y=B y x) (hMul : ∀ x y z, B x y*B x z=B x (y+z))
    (hOrth : ∀ x, (∑ y, B x y)=if x=0 then (Fintype.card T:ℚ) else 0)
    (htwo : ∀ x : T, x+x=0) (x y : T) :
    (∑ z, B x z*B y z) = if x=y then (Fintype.card T:ℚ) else 0 := by
  classical
  have hEq : x+y=0 ↔ x=y := by
    constructor
    · intro h
      calc x=x+(y+y) := by rw [htwo,add_zero]
           _=y := by rw [← add_assoc,h,zero_add]
    · intro h
      rw [h,htwo]
  have hm (z : T) : B x z*B y z=B (x+y) z := by
    rw [hSym x z,hSym y z,hMul,hSym z (x+y)]
  simp only [hm,hOrth,hEq]

theorem parseval (B : T → T → ℚ) (a : T → ℚ)
    (hSym : ∀ x y, B x y=B y x) (hMul : ∀ x y z, B x y*B x z=B x (y+z))
    (hOrth : ∀ x, (∑ y, B x y)=if x=0 then (Fintype.card T:ℚ) else 0)
    (htwo : ∀ x : T, x+x=0) :
    (∑ x, transform B a x ^ 2)=(Fintype.card T:ℚ)*(∑ x,a x^2) := by
  classical
  have HH (x : T) : transform B a x^2 =
      ∑ y, ∑ z, (a y*a z)*(B y x*B z x) := by
    unfold transform
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    ring
  simp only [HH]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,y]
    rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,indicator_orthogonal B hSym hMul hOrth htwo]
  have h (y : T) : (∑ z, a y*a z*(if y=z then (Fintype.card T:ℚ) else 0)) =
      a y^2*(Fintype.card T:ℚ) := by
    rw [Finset.sum_eq_single y]
    · simp [pow_two]
    · intro z _ haz
      simp [Ne.symm haz]
    · simp
  simp only [h,← Finset.sum_mul,mul_comm (a:=(Fintype.card T:ℚ))]

theorem signed_energy (B : T → T → ℚ) (p : T → ℚ) (e : ℚ) (a : T → ℚ)
    (he : e^2=1) (hp : ∀ x, p x^2=1)
    (hPol : ∀ x y, p (x+y)=e*p x*p y*B x y)
    (hSym : ∀ x y, B x y=B y x) (hMul : ∀ x y z, B x y*B x z=B x (y+z)) :
    (∑ x, p x*transform B a x^2) = (e*∑ x,p x)*correlation p a := by
  have hExpand (x : T) : p x*transform B a x^2 =
      ∑ y, ∑ z, (a y*a z)*(p x*B x (y+z)) := by
    unfold transform
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    rw [← hMul,hSym x y,hSym x z]
    ring
  simp only [hExpand]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,y]
    rw [Finset.sum_comm]
  conv_lhs => simp only [← Finset.mul_sum]
  change (∑ y, ∑ z, (a y*a z)*transform B p (y+z)) = _
  simp only [phase_dual B p e he hp hPol]
  unfold correlation
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem square_lower (B : T → T → ℚ) (p : T → ℚ) (e : ℚ) (a : T → ℚ)
    (hCard : Fintype.card T=16384) (he : e^2=1) (hp : ∀ x, p x^2=1)
    (hPol : ∀ x y, p (x+y)=e*p x*p y*B x y)
    (hSym : ∀ x y, B x y=B y x) (hMul : ∀ x y z, B x y*B x z=B x (y+z))
    (hOrth : ∀ x, (∑ y, B x y)=if x=0 then (Fintype.card T:ℚ) else 0)
    (htwo : ∀ x : T, x+x=0)
    (hOdd : ∀ x, p x= -1 → 1≤transform B a x^2) :
    (127-|correlation p a|)/128 ≤ ∑ x,a x^2 := by
  classical
  have hP := parseval B p hSym hMul hOrth htwo
  have he' : |e|=1 := by
    have h' : |e|^2=1 := by simpa only [sq_abs] using he
    nlinarith [abs_nonneg e]
  have h0 : |(∑ x,p x)|=128 := by
    simp only [phase_dual B p e he hp hPol,mul_pow,he,hp,one_mul,mul_one,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard] at hP
    have hh : |(∑ x,p x)|^2=128^2 := by rw [sq_abs]; norm_num at hP ⊢; linarith only [hP]
    nlinarith [abs_nonneg (∑ x,p x)]
  have hp' (x : T) : p x=1 ∨ p x= -1 := by
    have hi : (p x-1)*(p x+1)=0 := by linear_combination hp x
    rcases mul_eq_zero.mp hi with h|h <;> [left;right] <;> linarith
  have hsign (x : T) : p x=1-2*(if p x= -1 then 1 else 0) := by
    rcases hp' x with h|h <;> norm_num [h]
  let O := Finset.univ.filter (fun x : T => p x= -1)
  have hCount : (8128:ℚ)≤O.card := by
    have hv : (∑ x,p x)=16384-2*(O.card:ℚ) := by
      rw [Finset.sum_congr rfl (fun x _ => hsign x),Finset.sum_sub_distrib,← Finset.mul_sum,
        ← Finset.sum_filter,Finset.sum_const,Finset.sum_const,Finset.card_univ,hCard]
      simp only [nsmul_eq_mul,mul_one,O]
      norm_num
    have hle := (le_abs_self (∑ x,p x)).trans_eq h0
    rw [hv] at hle
    linarith
  have hBound :
      (∑ x, p x*transform B a x^2) + 2*(O.card:ℚ) ≤
        ∑ x, transform B a x^2 := by
    have H (x : T) : p x*transform B a x^2 + 2*(if p x= -1 then 1 else 0) ≤
        transform B a x^2 := by
      rcases hp' x with h|h
      · norm_num [h]
      · simp [h]
        linarith [hOdd x h]
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => H x)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
    exact hsum
  have hE := signed_energy B p e a he hp hPol hSym hMul
  have hLo := neg_abs_le ((e*∑ x,p x)*correlation p a)
  have hAbs : |(e*∑ x,p x)*correlation p a|=128*|correlation p a| := by
    rw [abs_mul,abs_mul,he',h0,one_mul]
  rw [hAbs,← hE] at hLo
  have hWalsh := parseval B a hSym hMul hOrth htwo
  rw [hCard] at hWalsh
  norm_num at hWalsh
  linarith only [hWalsh,hLo,hCount,hBound]

#print axioms square_lower
end
end Zaremsky.QuadraticEnergy
