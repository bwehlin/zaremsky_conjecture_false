import Std

/-! Exact arithmetic at the end of the mass-one spectral half argument.
Pair masses are raw Walsh numerators at denominator 16384. -/
namespace Zaremsky.HalfScalars

def sq (a : Int) : Int := a*a

private theorem sq_nonneg (a : Int) : 0 ≤ sq a := by
  unfold sq
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem sq_one (a : Int) (ha : a ≠ 0) : 1 ≤ sq a := by
  have he : (a-1)*(a+1) = sq a-1 := by
    unfold sq
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  by_cases h : 0 ≤ a
  · have h₁ : 0 ≤ (a-1)*(a+1) := Int.mul_nonneg (by omega) (by omega)
    omega
  · have h₁ : 0 ≤ (a-1)*(a+1) := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    omega

theorem square_cmp (a c : Int) (h₁ : -c ≤ a) (h₂ : a ≤ c) : sq a ≤ sq c := by
  have hn : 0 ≤ (c-a)*(c+a) := Int.mul_nonneg (by omega) (by omega)
  have he : (c-a)*(c+a) = sq c - sq a := by
    unfold sq
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm c a]
    omega
  omega

theorem sq_eq (a c : Int) (h : sq a = sq c) : a = c ∨ a = -c := by
  have he : (a-c)*(a+c) = sq a - sq c := by
    unfold sq
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm a c]
    omega
  have ht : (a-c)*(a+c) = 0 := by omega
  rcases Int.mul_eq_zero.mp ht with h' | h' <;> omega

private theorem sq_mod4 (a : Int) : sq a % 4 = a % 2 := by
  unfold sq
  rw [Int.mul_emod]
  have h : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> omega

private theorem sq_scale2 (a : Int) : sq (2*a) = 4*sq a := by
  change (2*a)*(2*a) = (2*2)*(a*a)
  ac_rfl

private theorem two_squares_pow_two (n : Nat) (a b : Int)
    (h : sq a + sq b = sq ((2 : Int)^n)) : a = 0 ∨ b = 0 := by
  induction n generalizing a b with
  | zero =>
    simp [sq] at h
    by_cases ha : a = 0
    · exact Or.inl ha
    by_cases hb : b = 0
    · exact Or.inr hb
    have h₁ := sq_one a ha
    have h₂ := sq_one b hb
    unfold sq at h₁ h₂
    omega
  | succ n ih =>
    rw [Int.pow_succ, Int.mul_comm _ (2 : Int), sq_scale2] at h
    have hm : (sq a + sq b) % 4 = 0 := by rw [h]; omega
    rw [Int.add_emod, sq_mod4 a, sq_mod4 b] at hm
    have ha : a = 2 * (a/2) := by omega
    have hb : b = 2 * (b/2) := by omega
    have hh : sq (a/2) + sq (b/2) = sq ((2 : Int)^n) := by
      have he : sq (2*(a/2)) + sq (2*(b/2)) = 4*sq ((2 : Int)^n) := by
        rwa [← ha, ← hb]
      rw [sq_scale2, sq_scale2] at he
      omega
    rcases ih (a/2) (b/2) hh with e | e <;> omega

theorem one_pair (p q : Int) (h : p+q = 16384) (hE : sq (p-q) = sq 8192) :
    p % 4096 = 0 ∧ q % 4096 = 0 := by
  rcases sq_eq _ _ hE with e | e <;> omega

theorem two_pairs (p q r s : Int) (h₁ : p+q = 8192) (h₂ : r+s = 8192)
    (hE : sq (p-q) + sq (r-s) = sq 8192) :
    p % 4096 = 0 ∧ q % 4096 = 0 ∧ r % 4096 = 0 ∧ s % 4096 = 0 := by
  have H : sq (p-q) + sq (r-s) = sq ((2 : Int)^13) := hE
  rcases two_squares_pow_two 13 _ _ H with h | h
  · rw [h] at hE
    have e : sq (r-s) = sq 8192 := by simpa [sq] using hE
    rcases sq_eq _ _ e with e | e <;> omega
  · rw [h] at hE
    have e : sq (p-q) = sq 8192 := by simpa [sq] using hE
    rcases sq_eq _ _ e with e | e <;> omega

private theorem one_of_four_sq (a b c d : Int)
    (ha : -4096 ≤ a ∧ a ≤ 4096) (hb : -4096 ≤ b ∧ b ≤ 4096)
    (hc : -4096 ≤ c ∧ c ≤ 4096) (hd : -4096 ≤ d ∧ d ≤ 4096)
    (hE : sq a + sq b + sq c + sq d = sq 8192) :
    sq a = sq 4096 ∧ sq b = sq 4096 ∧ sq c = sq 4096 ∧ sq d = sq 4096 := by
  have h₁ := square_cmp a 4096 ha.1 ha.2
  have h₂ := square_cmp b 4096 hb.1 hb.2
  have h₃ := square_cmp c 4096 hc.1 hc.2
  have h₄ := square_cmp d 4096 hd.1 hd.2
  unfold sq at *
  omega

theorem four_pairs (p q r s u v y z : Int)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h₁ : p+q = 4096) (h₂ : r+s = 4096) (h₃ : u+v = 4096) (h₄ : y+z = 4096)
    (hE : sq (p-q) + sq (r-s) + sq (u-v) + sq (y-z) = sq 8192) :
    (p % 4096 = 0 ∧ q % 4096 = 0) ∧ (r % 4096 = 0 ∧ s % 4096 = 0) ∧
      (u % 4096 = 0 ∧ v % 4096 = 0) ∧ (y % 4096 = 0 ∧ z % 4096 = 0) := by
  obtain ⟨ha,hb,hc,hd⟩ := one_of_four_sq (p-q) (r-s) (u-v) (y-z)
    (by omega) (by omega) (by omega) (by omega) hE
  exact ⟨(sq_eq _ _ ha).elim (fun e => by omega) (fun e => by omega),
    (sq_eq _ _ hb).elim (fun e => by omega) (fun e => by omega),
    (sq_eq _ _ hc).elim (fun e => by omega) (fun e => by omega),
    (sq_eq _ _ hd).elim (fun e => by omega) (fun e => by omega)⟩

#print axioms one_pair
#print axioms two_pairs
#print axioms four_pairs
end Zaremsky.HalfScalars
