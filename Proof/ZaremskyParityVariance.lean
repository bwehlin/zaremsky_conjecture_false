import Std

/-! Exact integer variance bounds for one fiber of the Fourier projection.
No probability, division or fixed-width integer enters the statement. -/
namespace Zaremsky.ParityVariance

def total (a : List α) (f : α → Int) : Int := (a.map f).sum

private theorem total_add (a : List α) (f g : α → Int) :
    total a (fun x => f x + g x) = total a f + total a g := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change f x + g x + total a (fun t => f t + g t) =
      f x + total a f + (g x + total a g)
    rw [ih]
    ac_rfl

private theorem total_mul (a : List α) (f : α → Int) (c : Int) :
    total a (fun x => c * f x) = c * total a f := by
  induction a with
  | nil => simp [total]
  | cons x a ih =>
    change c * f x + total a (fun t => c * f t) = c * (f x + total a f)
    rw [ih, Int.mul_add]

private theorem total_congr (a : List α) (f g : α → Int)
    (h : ∀ x ∈ a, f x = g x) : total a f = total a g := by
  unfold total
  exact congrArg List.sum (List.map_congr_left h)

private theorem total_le (a : List α) (f g : α → Int)
    (h : ∀ x ∈ a, f x ≤ g x) : total a f ≤ total a g := by
  induction a with
  | nil => exact Int.le_refl _
  | cons x a ih =>
    have hx := h x (by simp)
    have ha := ih (fun y hy => h y (by simp [hy]))
    change f x + total a f ≤ g x + total a g
    omega

private theorem total_const (a : List α) (k : Int) :
    total a (fun _ => k) = k * a.length := by
  induction a with
  | nil => simp [total]
  | cons x a ih =>
    change k + total a (fun _ => k) = k * ((a.length + 1 : Nat) : Int)
    rw [ih, Int.natCast_add, Int.mul_add]
    simp [Int.add_comm]

private theorem cross_square (x y : Int) :
    (x-y)*(x-y) = x*x + (-2*x)*y + y*y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  rw [Int.mul_comm y x, Int.mul_assoc, show (-2 : Int) = -1 + -1 by rfl,
    Int.add_mul]
  simp only [Int.neg_mul, Int.one_mul]
  omega

private theorem nonzero_square (d : Int) (h : d ≠ 0) : 1 ≤ d*d := by
  have hm : (d-1)*(d+1) = d*d-1 := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  by_cases hd : 1 ≤ d
  · have hp := Int.mul_nonneg (a := d-1) (b := d+1) (by omega) (by omega)
    omega
  · have hp := Int.mul_nonpos_of_nonneg_of_nonpos (a := -(d-1)) (b := d+1)
      (by omega) (by omega)
    rw [Int.neg_mul] at hp
    omega

def even (i : Int) : Int := if i % 2 = 0 then 1 else 0
def odd (i : Int) : Int := if i % 2 = 0 then 0 else 1

private theorem parity_lower (x y : Int) :
    even x * odd y + odd x * even y ≤ (x-y)*(x-y) := by
  have hn : 0 ≤ (x-y)*(x-y) := by
    by_cases hh : 0 ≤ x-y
    · exact Int.mul_nonneg hh hh
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold even odd
  by_cases hx : x % 2 = 0 <;> by_cases hy : y % 2 = 0
  · simpa [hx, hy] using hn
  · have hk : x-y ≠ 0 := by omega
    simpa [hx, hy] using nonzero_square (x-y) hk
  · have hk : x-y ≠ 0 := by omega
    simpa [hx, hy] using nonzero_square (x-y) hk
  · simpa [hx, hy] using hn

theorem pair_energy_identity (a : List α) (f : α → Int) :
    total a (fun x => total a (fun y => (f x - f y)*(f x-f y))) =
      2 * ((a.length : Int) * total a (fun x => f x * f x) - total a f * total a f) := by
  have h (x : α) : total a (fun y => (f x - f y)*(f x-f y)) =
      (f x*f x)*a.length + (-2*f x)*total a f + total a (fun y => f y*f y) := by
    calc
      _ = total a (fun y => (f x*f x) + ((-2*f x)*f y) + f y*f y) :=
        total_congr _ _ _ (fun y _ => cross_square (f x) (f y))
      _ = _ := by rw [total_add, total_add, total_mul a f (-2*f x), total_const]
  calc
    _ = total a (fun x => (a.length : Int)*(f x*f x) + (-2*total a f)*f x +
        total a (fun y => f y*f y)) := by
      apply total_congr
      intro x _
      rw [h x]
      congr 1
      rw [Int.mul_comm (f x*f x) (a.length : Int)]
      congr 1
      ac_rfl
    _ = _ := by
      rw [total_add, total_add, total_mul, total_mul, total_const]
      rw [Int.mul_comm (total a (fun y => f y * f y)) (a.length : Int)]
      rw [Int.mul_assoc, Int.mul_sub, show (-2 : Int) = - (2 : Int) by rfl, Int.neg_mul]
      omega

/-- For integral coordinates the variance of a fiber is at least the
product of its even and odd proportions, after clearing denominators. -/
theorem variance_at_least_parity (a : List α) (f : α → Int) :
    total a (fun x => even (f x)) * total a (fun x => odd (f x)) ≤
      (a.length : Int) * total a (fun x => f x * f x) - total a f * total a f := by
  let E := total a (fun x => even (f x))
  let O := total a (fun x => odd (f x))
  have h : total a (fun x => total a (fun y =>
      even (f x) * odd (f y) + odd (f x) * even (f y))) = 2 * (E*O) := by
    calc
      _ = total a (fun x => O*even (f x) + E*odd (f x)) := by
        apply total_congr
        intro x _
        rw [total_add, total_mul, total_mul,
          Int.mul_comm O, Int.mul_comm E]
      _ = _ := by
        rw [total_add, total_mul, total_mul]
        change O*E + E*O = _
        rw [Int.mul_comm O E]
        omega
  have hle := total_le a _ _ (fun x _ =>
    total_le a _ _ (fun y _ => parity_lower (f x) (f y)))
  rw [h, pair_energy_identity] at hle
  change E * O ≤ _
  omega

#print axioms variance_at_least_parity

end Zaremsky.ParityVariance
