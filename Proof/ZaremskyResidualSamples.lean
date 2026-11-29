import ZaremskyFlatRemoval
import ZaremskyContraction
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Zaremsky.ResidualSamples

open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.FlatRemoval

def multiplicity (r : Word → Int) (a : Label) : Nat :=
  (walsh r a.val / 4096).toNat

/-- One slot per quarter unit of spectral mass, retaining multiplicity. -/
abbrev Slot (r : Word → Int) := Σ a : Label, Fin (multiplicity r a)

noncomputable instance (r : Word → Int) : Fintype (Slot r) := Sigma.instFintype

private theorem raw_mult (r : Word → Int) (a : Label)
    (hp : ∀ x ∈ labels, 0 ≤ walsh r x)
    (hq : ∀ x ∈ labels, walsh r x % 4096 = 0) :
    (4096 : Int) * (multiplicity r a : Int) = walsh r a.val := by
  have hdiv : 0 ≤ walsh r a.val / 4096 := by
    have hh := hp a.val a.property
    omega
  have hr := hq a.val a.property
  simp only [multiplicity, Int.toNat_of_nonneg hdiv]
  omega

theorem sum_slots (r : Word → Int) (g : Word → Int) :
    (∑ s : Slot r, g s.1.val) = ∑ a : Label, (multiplicity r a : Int) * g a.val := by
  rw [Fintype.sum_sigma]
  simp [nsmul_eq_mul]

/-- Exact integer reconstruction: the slot sum of a character is
four times the corresponding physical moment. -/
theorem sum_slots_character (r : Word → Int)
    (hp : ∀ x ∈ labels, 0 ≤ walsh r x)
    (hq : ∀ x ∈ labels, walsh r x % 4096 = 0)
    (x : Word) (hx : x ∈ labels) :
    (∑ s : Slot r, χ x s.1.val) = 4 * r x := by
  have h : 4096 * (∑ s : Slot r, χ x s.1.val) = 16384 * r x := by
    rw [sum_slots, Finset.mul_sum]
    simp_rw [← mul_assoc, raw_mult r _ hp hq]
    rw [sum_labels (fun a => walsh r a * χ x a)]
    exact walsh_involution r x hx
  omega

theorem sixteen_slots (r : Word → Int) (h0 : r FlatRemoval.origin = 4)
    (hp : ∀ x ∈ labels, 0 ≤ walsh r x)
    (hq : ∀ x ∈ labels, walsh r x % 4096 = 0) :
    Fintype.card (Slot r) = 16 := by
  have hf : ∀ a : Word, χ FlatRemoval.origin a = 1 := by
    intro a
    unfold χ
    have hh (n : Nat) (t : Word) : dot (List.replicate n false) t = false := by
      induction n generalizing t with
      | zero => simp [dot]
      | succ n ih => cases t <;> simp [List.replicate_succ, dot, ih]
    rw [FlatRemoval.origin, hh]
    rfl
  have h := sum_slots_character r hp hq FlatRemoval.origin origin_mem
  simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, h0] at h
  omega

variable {I : Type*}

def triple (u : I → Word) (i j k : I) : Word := xorWord (xorWord (u i) (u j)) (u k)

theorem xor_mem (a b : Word) (ha : a ∈ labels) (hb : b ∈ labels) :
    xorWord a b ∈ labels := by
  have h := xorWord_length a b ((mem_words_length ha).trans (mem_words_length hb).symm)
  rw [labels, ← h.trans (mem_words_length ha)]
  exact mem_words_of_length _

theorem chi_triple (u : I → Word) (hu : ∀ i, u i ∈ labels) (i j k : I) (a : Word) :
    χ (triple u i j k) a = χ (u i) a * χ (u j) a * χ (u k) a := by
  unfold triple
  rw [chi_xorWord a _ _ ((mem_words_length (xor_mem _ _ (hu i) (hu j))).trans
      (mem_words_length (hu k)).symm),
    chi_xorWord a _ _ ((mem_words_length (hu i)).trans (mem_words_length (hu j)).symm)]

def signSample (r : Word → Int) (u : I → Word) (s : Int) (a : Slot r) (i : I) :
    Contraction.T := (s * χ (u i) a.1.val : Int)

theorem chi_sq (a b : Word) : χ a b * χ a b = 1 := by
  unfold χ
  cases dot a b <;> decide

/-- Turn the residual's exact Fourier moments into the ternary pair
equations. The input moment conditions are expressed on the original
normalized candidate and on the removed baseline separately. -/
theorem residual_pair_equations {I G : Type*} [Fintype I]
    [AddCommGroup G] [DecidableEq G] (f b : Word → Int)
    (hf : f FlatRemoval.origin = 6) (hb : b FlatRemoval.origin = 2)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (heven : ∀ a ∈ labels, b a % 2 = 0)
    (hdom : ∀ a ∈ labels, walsh b a ≤ walsh f a)
    (u : I → Word) (hu : ∀ i, u i ∈ labels)
    (s : Int) (hs : s * s = 1)
    (v : I → G) (t : I → Int) (ht : ∀ i, t i * t i = 1)
    (hfirst : ∀ i, s * f (u i) = 1)
    (hthird : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f (triple u i j k) = 0)
    (hbFirst : ∀ i, s * b (u i) = if v i = 0 then 2 * t i else 0)
    (hbThird : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      s * b (triple u i j k) =
      if v k = v i + v j then 2 * t i * t j * t k else 0)
    (l : I → Contraction.T)
    (hker : ∀ a : Slot (fun x => f x - b x), (∑ i, signSample _ u s a i * l i) = 0) :
    Contraction.PairEquations v (fun i => (t i : Contraction.T)) l := by
  let r := fun a => f a - b a
  let Y := signSample r u s
  have hp (a : Word) (ha : a ∈ labels) : 0 ≤ walsh r a := by
    rw [show walsh r a = walsh f a - walsh b a from walsh_sub _ _ _ ha]
    exact sub_nonneg.mpr (hdom a ha)
  have hq (a : Word) (ha : a ∈ labels) : walsh r a % 4096 = 0 := by
    rw [show walsh r a = walsh f a - walsh b a from walsh_sub _ _ _ ha]
    exact removal_congruence f b hf hb hpar heven hdom a ha
  have hcast (a : Word) (ha : a ∈ labels) :
      (∑ p : Slot r, (χ a p.1.val : Contraction.T)) = (4 : Contraction.T) * (r a : Contraction.T) := by
    have h := congrArg (fun z : Int => (z : Contraction.T)) (sum_slots_character r hp hq a ha)
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using h
  have hsign (a : Slot r) (i : I) : Y a i * Y a i = 1 := by
    change (((s * χ (u i) a.1.val : Int) : Contraction.T) * ((s * χ (u i) a.1.val : Int) : Contraction.T)) = 1
    rw [← Int.cast_mul]
    have hh : (s * χ (u i) a.1.val) * (s * χ (u i) a.1.val) = 1 := by
      rw [mul_mul_mul_comm, hs, chi_sq, one_mul]
    rw [hh, Int.cast_one]
  have hphase (i : I) : (t i : Contraction.T) * (t i : Contraction.T) = 1 := by
    rw [← Int.cast_mul, ht, Int.cast_one]
  have hproduct (i j k : I) (a : Slot r) :
      Y a i * Y a j * Y a k = (s * χ (triple u i j k) a.1.val : Int) := by
    unfold Y signSample
    rw [← Int.cast_mul, ← Int.cast_mul]
    congr 1
    rw [chi_triple u hu]
    calc
      _ = (s * s) * (s * (χ (u i) a.1.val * χ (u j) a.1.val * χ (u k) a.1.val)) := by ring
      _ = _ := by rw [hs, one_mul]
  have h4 : (4 : Contraction.T) = 1 := by decide
  have h2 : (2 : Contraction.T) = -1 := by decide
  have hfreq (x : Word) (hx : x ∈ labels) :
      (∑ p : Slot r, ((s * χ x p.1.val : Int) : Contraction.T)) =
        (s * f x : Int) - (s * b x : Int) := by
    simp_rw [Int.cast_mul, ← Finset.mul_sum, hcast x hx, h4, one_mul, r,
      Int.cast_sub, mul_sub]
  have hF (i : I) :
      (∑ a : Slot r, Y a i) = 1 + (if v i = 0 then (t i : Contraction.T) else 0) := by
    change (∑ a : Slot r, ((s * χ (u i) a.1.val : Int) : Contraction.T)) = _
    rw [hfreq (u i) (hu i), hfirst, hbFirst, Int.cast_one]
    by_cases h : v i = 0 <;> simp [h, Int.cast_mul, h2, sub_eq_add_neg]
  have hT (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (∑ a : Slot r, Y a i * Y a j * Y a k) =
        if v k = v i + v j then (t i : Contraction.T) * t j * t k else 0 := by
    simp_rw [hproduct i j k]
    rw [hfreq (triple u i j k) (xor_mem _ _ (xor_mem _ _ (hu i) (hu j)) (hu k)),
      hthird i j k hij hik hjk, hbThird i j k hij hik hjk]
    by_cases h : v k = v i + v j <;> simp [h, Int.cast_mul, h2]
  intro i j hij
  exact Contraction.contract v _ l Y hphase hsign hF hT hker i j hij

#print axioms sum_slots_character
#print axioms sixteen_slots
#print axioms residual_pair_equations

end Zaremsky.ResidualSamples
