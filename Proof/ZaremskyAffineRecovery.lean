import ZaremskyAffineBaseline
import ZaremskyTypeRecovery

namespace Zaremsky.AffineRecovery
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.ResidualSamples Zaremsky.AffineBaseline

variable {I P : Type*} [AddCommGroup P]

def rowSign (r : Word → Int) (u : I → Word) (s : Int)
    (a : Slot r) (i : I) : Int := s * χ (u i) a.1.val

theorem rowSign_sq (r : Word → Int) (u : I → Word) (s : Int)
    (hs : s*s = 1) (a : Slot r) (i : I) :
    rowSign r u s a i * rowSign r u s a i = 1 := by
  unfold rowSign
  rw [mul_mul_mul_comm, hs, chi_sq, mul_one]

theorem rowSign_sign (r : Word → Int) (u : I → Word) (s : Int)
    (hs : s*s = 1) (a : Slot r) (i : I) :
    rowSign r u s a i = 1 ∨ rowSign r u s a i = -1 := by
  have h := rowSign_sq r u s hs a i
  have hh : (rowSign r u s a i - 1) * (rowSign r u s a i + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hh with he | he <;> omega

private theorem slot_sum (r : Word → Int) (s : Int)
    (hn : ∀ a ∈ labels, 0 ≤ walsh r a) (hq : ∀ a ∈ labels, walsh r a % 4096 = 0)
    (x : Word) (hx : x ∈ labels) :
    (∑ a : Slot r, s * χ x a.1.val) = 4 * (s * r x) := by
  rw [← Finset.mul_sum, sum_slots_character r hn hq x hx]
  ring

/-- In sixteen quarter slots, a nonzero type supplies ten positive
samples and six negative samples. Each off-diagonal residual triple
moment is exactly the signed contribution of its recovery edge. -/
theorem affine_signed_gram [DecidableEq I] [DecidableEq (P →+ Bit)] (A : IndexedFlat P)
    (f : Word → Int) (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a)
    (u : I → Word) (hu : ∀ i, u i ∈ labels)
    (s : Int) (hs : s*s = 1)
    (hthird : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f (triple u i j k) = 0)
    (i : I) (hfirst : s * f (u i) = 1) (hi : probe A (u i) ≠ 0) :
    let r := fun x => f x - physical A x
    let Y := rowSign r u s
    let v := fun j => probe A (u j)
    let t := baseSign A u s
    Fintype.card (Slot r) = 16 ∧
      (∑ a : Slot r, Y a i) = 4 ∧
      ∀ j k, i ≠ j → i ≠ k →
        (∑ a : Slot r, Y a i * Y a j * Y a k) =
          if j = k then 4 else if v k = v i + v j then -8 * t i * t j * t k else 0 := by
  dsimp only
  let r := fun x => f x - physical A x
  let Y := rowSign r u s
  have h0 : r FlatRemoval.origin = 4 := by simp [r,hf,physical_origin]
  have hn (a : Word) (ha : a ∈ labels) : 0 ≤ walsh r a :=
    (walsh_sub _ _ _ ha).symm ▸ sub_nonneg.mpr (hdom a ha)
  have hq (a : Word) (ha : a ∈ labels) : walsh r a % 4096 = 0 := by
    change walsh (fun x => f x - physical A x) a % 4096 = 0
    rw [walsh_sub _ _ _ ha]
    exact FlatRemoval.removal_congruence f _ hf (physical_origin A) hpar
      (fun x _ => physical_even A x) hdom a ha
  have hsum : (∑ a : Slot r, Y a i) = 4 := by
    change (∑ a : Slot r, s * χ (u i) a.1.val) = 4
    rw [slot_sum r s hn hq _ (hu i)]
    simp [r, mul_sub, hfirst, first_moment A u s, hi]
  refine ⟨sixteen_slots r h0 hn hq, hsum, ?_⟩
  intro j k hij hik
  change (∑ a : Slot r, Y a i * Y a j * Y a k) = _
  by_cases hjk : j = k
  · subst k
    simpa only [mul_assoc, Y, rowSign_sq _ _ _ hs, mul_one, if_true] using hsum
  · rw [if_neg hjk]
    have hmem : triple u i j k ∈ labels := xor_mem _ _ (xor_mem _ _ (hu i) (hu j)) (hu k)
    have hp (a : Slot r) : Y a i * Y a j * Y a k = s * χ (triple u i j k) a.1.val := by
      simp only [Y,rowSign,chi_triple u hu]
      calc
        _ = (s*s) * (s * (χ (u i) a.1.val * χ (u j) a.1.val * χ (u k) a.1.val)) := by ring
        _ = _ := by rw [hs,one_mul]
    simp only [hp]
    rw [slot_sum r s hn hq _ hmem]
    change 4 * (s * (f (triple u i j k) - physical A (triple u i j k))) = _
    rw [mul_sub, hthird i j k hij hik hjk, mul_zero, zero_sub, third_moment A u hu s hs]
    by_cases he : probe A (u k) = probe A (u i) + probe A (u j)
    · simp only [he, if_true]; ring
    · simp [he]

/-- Each nonzero type admits four to six unordered recovery pairs in the
remaining fourteen columns. The pairs are actual pairs of occupied types,
with multiplicities accounted for by the signed Gram argument. -/
theorem affine_four_to_six [Fintype I] [DecidableEq I] [DecidableEq (P →+ Bit)]
    (A : IndexedFlat P) (f : Word → Int) (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a)
    (u : I → Word) (hu : ∀ i, u i ∈ labels)
    (hI : Fintype.card I = 15) (s : Int) (hs : s*s = 1)
    (hthird : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f (triple u i j k) = 0)
    (i : I) (hfirst : s * f (u i) = 1) (hi : probe A (u i) ≠ 0) :
    let v : {j : I // j ≠ i} → (P →+ Bit) := fun j => probe A (u j.val)
    let d := probe A (u i)
    4 ≤ (TypeRecovery.reps v d).card ∧ (TypeRecovery.reps v d).card ≤ 6 := by
  dsimp only
  classical
  let J := {j : I // j ≠ i}
  let r := fun x => f x - physical A x
  let W : Slot r → ℚ := fun a => rowSign r u s a i
  let Y : Slot r → J → ℚ := fun a j => rowSign r u s a j.val
  let t (j : J) : ℚ := baseSign A u s j.val
  let q : ℚ := baseSign A u s i
  let v (j : J) := probe A (u j.val)
  let d := probe A (u i)
  letI : Fintype {r : Slot r // 0 < W r} := Fintype.ofFinite _
  letI : Fintype {r : Slot r // W r < 0} := Fintype.ofFinite _
  letI : Fintype {r : Slot r // ¬0 < W r} := Fintype.ofFinite _
  obtain ⟨hcard,hm,hgram⟩ := affine_signed_gram A f hf hpar hdom u hu s hs hthird i hfirst hi
  have hsign (a : Slot r) := rowSign_sign r u s hs a i
  have hpos : Fintype.card {r : Slot r // 0 < W r} = 10 := by
    have he (a : Slot r) : rowSign r u s a i = 2 * (if 0 < W a then (1:Int) else 0) - 1 := by
      rcases hsign a with h | h <;> simp [W,h,show ¬ (1:ℚ) < 0 by decide]
    have hx : 2 * (Fintype.card {r : Slot r // 0 < W r} : Int) - 16 = 4 := by
      have hsum : (∑ a : Slot r, rowSign r u s a i) = 4 := hm
      rw [← hsum]
      simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
      rw [Fintype.card_subtype]
      -- Compare the indicator sum directly.
      have hc : Fintype.card (Slot r) = 16 := hcard
      rw [hc]
      have hsumi : (∑ a : Slot r, if 0 < W a then (1 : Int) else 0) =
          ((Finset.univ.filter (fun a => 0 < W a)).card : Int) := by
        rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsumi]
      rfl
    omega
  have hneg : Fintype.card {r : Slot r // W r < 0} = 6 := by
    have hiff (a : Slot r) : W a < 0 ↔ ¬ 0 < W a := by
      rcases hsign a with h | h <;> simp [W,h,show ¬ (1:ℚ) < 0 by decide]
    rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_compl, hcard,hpos]
  have hJ : Fintype.card J = 14 := by
    change Fintype.card {j : I // ¬j = i} = 14
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hI]
  have hd : d+d=0 := by
    have hb : ∀ a : Bit, a+a=0 := by decide
    ext p
    exact hb _
  have hsq (j : I) : ((baseSign A u s j : Int) : ℚ)^2 = 1 := by
    rw [pow_two, ← Int.cast_mul, baseSign_sq _ _ _ hs, Int.cast_one]
  have hG (j k : J) : (∑ a : Slot r, W a * Y a j * Y a k) =
      (if j=k then 4 else 0) + (if v k = v j+d then -8*q*t j*t k else 0) := by
    have h := congrArg (fun m : Int => (m : ℚ))
      (hgram j.val k.val (Ne.symm j.property) (Ne.symm k.property))
    have htype : v j ≠ v j + d := fun he => hi (add_left_cancel (he.symm.trans (add_zero _).symm))
    by_cases he : j = k
    · subst k
      simpa [htype, W,Y,Int.cast_sum,Int.cast_mul] using h
    · have he' : j.val ≠ k.val := fun hh => he (Subtype.ext hh)
      by_cases hx : v k = v j+d
      · have hx' : probe A (u k.val) = probe A (u i) + probe A (u j.val) := by
          simpa [v,d, add_comm] using hx
        simpa [he,he',hx,hx', W,Y,q,t,Int.cast_sum,Int.cast_mul] using h
      · have hx' : probe A (u k.val) ≠ probe A (u i) + probe A (u j.val) := by
          simpa [v,d, add_comm] using hx
        simpa [he,he',hx,hx', W,Y,Int.cast_sum,Int.cast_mul] using h
  have H := TypeRecovery.recovery_pair_bounds Y W v d hd hi t q (fun j => hsq j.val) (hsq i) hG
  rw [hJ,hpos,hneg] at H
  change 4 ≤ (TypeRecovery.reps v d).card ∧ (TypeRecovery.reps v d).card ≤ 6
  exact ⟨by omega, H.2⟩

#print axioms affine_signed_gram
#print axioms affine_four_to_six

end Zaremsky.AffineRecovery
