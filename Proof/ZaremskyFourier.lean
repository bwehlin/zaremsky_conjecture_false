import ZaremskyCertificate

/-!
Exact Walsh and parity calculations for the Fourier lemma.
This file proves the bent bound and the odd-mask mixed-difference bound.
It does not prove FourierRigidity.
-/

namespace Zaremsky.Fourier

open Zaremsky

/-- The Walsh transform, computed by successive splits into the two bit values. -/
def transform : Word → (Word → Int) → Int
  | [], f => f []
  | a :: g, f => transform g (fun x => f (false :: x)) +
    sgn a * transform g (fun x => f (true :: x))

private theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

private theorem transform_ext (g : Word) (f h : Word → Int)
    (he : ∀ x, x.length = g.length → f x = h x) : transform g f = transform g h := by
  induction g generalizing f h with
  | nil => exact he [] rfl
  | cons a g ih =>
    simp only [transform]
    rw [ih _ _ (fun x hx => he (false :: x) (by simp [hx])),
        ih _ _ (fun x hx => he (true :: x) (by simp [hx]))]

private theorem transform_add (g : Word) (f h : Word → Int) :
    transform g (fun x => f x + h x) = transform g f + transform g h := by
  induction g generalizing f h with
  | nil => rfl
  | cons a g ih =>
    simp only [transform]
    rw [ih (fun x => f (false :: x)) (fun x => h (false :: x)),
        ih (fun x => f (true :: x)) (fun x => h (true :: x)), Int.mul_add]
    omega

private theorem transform_mul (g : Word) (f : Word → Int) (k : Int) :
    transform g (fun x => k * f x) = k * transform g f := by
  induction g generalizing f with
  | nil => rfl
  | cons a g ih =>
    simp only [transform]
    rw [ih (fun x => f (false :: x)), ih (fun x => f (true :: x)), Int.mul_add]
    simp only [Int.mul_left_comm]

private theorem transform_neg (g : Word) (f : Word → Int) :
    transform g (fun x => -f x) = -transform g f := by
  simpa only [Int.neg_one_mul] using transform_mul g f (-1)

private theorem transform_sub (g : Word) (f h : Word → Int) :
    transform g (fun x => f x - h x) = transform g f - transform g h := by
  simpa only [Int.sub_eq_add_neg, transform_neg] using
    transform_add g f (fun x => -h x)

private theorem int_sum_append (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem sum_scale (xs : List α) (f : α → Int) (k : Int) :
    (xs.map (fun x => k * f x)).sum = k * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem transform_eq_sum (g : Word) (f : Word → Int) :
    transform g f = ((words g.length).map (fun x => f x * χ g x)).sum := by
  induction g generalizing f with
  | nil => simp [transform, words, χ, dot, sgn]
  | cons a g ih =>
    have h0 (x : Word) : χ (a :: g) (false :: x) = χ g x := by simp [χ, dot]
    have h1 (x : Word) : χ (a :: g) (true :: x) = sgn a * χ g x := by
      simp [χ, dot, sgn_xor]
    simp only [transform, ih, List.length_cons, words, List.map_append,
      int_sum_append, List.map_map, Function.comp_def, h0, h1]
    rw [← sum_scale]
    apply congrArg (fun z => ((words g.length).map (fun x => f (false :: x) * χ g x)).sum + z)
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    exact Int.mul_left_comm _ _ _

theorem transform_eq_walsh (g : Word) (hg : g ∈ labels) (f : Word → Int) :
    transform g f = walsh f g := by
  rw [transform_eq_sum, mem_words_length hg]
  rfl

/-- Parity of the lattice profile as a function of the number of low bits set. -/
def qbit (k : Nat) : Int := if k % 4 = 1 ∨ k % 4 = 2 then 1 else 0

def qsign (k : Nat) : Int := if k % 4 = 1 ∨ k % 4 = 2 then -1 else 1

theorem w_mod_eq_qbit (x : Word) : w x % 2 = qbit (bits x) := by
  unfold w fullWeight qbit
  split <;> omega

theorem qsign_of_w (x : Word) : sgn (decide (w x % 2 = 1)) = qsign (bits x) := by
  rw [w_mod_eq_qbit]
  unfold qbit qsign
  split <;> decide

private theorem qsign_period (k : Nat) : qsign (k + 2) = -qsign k := by
  unfold qsign
  split <;> split <;> omega

private theorem bits_cons (a : Bool) (x : Word) : bits (a :: x) = bits x + a.toNat := by
  change a.toNat + bits x = bits x + a.toNat
  omega

private def qF (b : Nat) (x : Word) : Int := qsign (bits x + b)

private theorem qF_step₀ (b : Nat) (x : Word) : qF b (false :: x) = qF b x := by
  simp [qF, bits_cons, Bool.toNat]

private theorem qF_step₁ (b : Nat) (x : Word) : qF b (true :: x) = qF (b+1) x := by
  simp only [qF, bits_cons, show Bool.toNat true = 1 from rfl]
  congr 1
  omega

private theorem qF_period (b : Nat) (x : Word) : qF (b+2) x = -qF b x := by
  simpa only [qF, Nat.add_assoc] using qsign_period (bits x+b)

private theorem qF_transform_one (a : Bool) (g : Word) (b : Nat) :
    transform (a :: g) (qF b) = transform g (qF b) + sgn a * transform g (qF (b+1)) := by
  simp only [transform]
  rw [transform_ext g _ (qF b) (fun x _ => qF_step₀ b x),
      transform_ext g _ (qF (b+1)) (fun x _ => qF_step₁ b x)]

private theorem qF_transform_two (a c : Bool) (g : Word) (b : Nat) :
    transform (a :: c :: g) (qF b) =
      (1 - sgn a * sgn c) * transform g (qF b) +
        (sgn a + sgn c) * transform g (qF (b+1)) := by
  rw [qF_transform_one, qF_transform_one c g b, qF_transform_one c g (b+1)]
  have hn : (b+1)+1 = b+2 := by omega
  rw [hn, transform_ext g _ (fun x => -qF b x) (fun x _ => qF_period b x), transform_neg]
  cases a <;> cases c <;> simp [sgn] <;> omega

/-- In even dimension 2m the relevant quadratic Walsh spectrum is exactly ±2^m. -/
theorem bent_recursive (m : Nat) (g : Word) (hg : g.length = 2*m) (b : Nat) :
    transform g (qF b) = (2 : Int)^m ∨ transform g (qF b) = -(2 : Int)^m := by
  induction m generalizing g b with
  | zero =>
    cases g with
    | nil =>
      simp only [transform, Int.pow_zero, qF, bits, Nat.zero_add, qsign]
      split <;> simp
    | cons a g => simp at hg
  | succ m ih =>
    cases g with
    | nil => simp at hg
    | cons a g =>
      cases g with
      | nil => simp at hg; omega
      | cons c g =>
        simp only [List.length_cons] at hg
        have hlen : g.length = 2*m := by omega
        have h0 := ih g hlen b
        have h1 := ih g hlen (b+1)
        rw [qF_transform_two, Int.pow_succ]
        cases a <;> cases c <;> simp [sgn] <;>
          rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega

theorem bent_parity (g : Word) (hg : g ∈ labels) :
    walsh (fun x => sgn (decide (w x % 2 = 1))) g = 128 ∨
      walsh (fun x => sgn (decide (w x % 2 = 1))) g = -128 := by
  have h := bent_recursive 7 g (mem_words_length hg) 0
  have he : transform g (qF 0) =
      transform g (fun x => sgn (decide (w x % 2 = 1))) := by
    apply transform_ext
    intro x _
    simp [qF, qsign_of_w]
  rw [he, transform_eq_walsh g hg] at h
  exact h


/-- A fixed frequency bit is some b; a mixed difference is none. -/
abbrev Plan := List (Option Bool)

def diffCount : Plan → Nat
  | [] => 0
  | none :: p => diffCount p + 1
  | (some _) :: p => diffCount p

def freeCount : Plan → Nat
  | [] => 0
  | none :: p => freeCount p
  | (some _) :: p => freeCount p + 1

theorem plan_length (p : Plan) : p.length = diffCount p + freeCount p := by
  induction p with
  | nil => rfl
  | cons a p ih => cases a <;> simp [diffCount, freeCount] <;> omega

def difference : Plan → (Word → Int) → Int
  | [], f => f []
  | none :: p, f => difference p (fun x => f (true :: x) - f (false :: x))
  | (some a) :: p, f => difference p (fun x => f (a :: x))

/-- Each differentiated bit in the companion physical sum must be 1. -/
def masked : Plan → (Word → Int) → Int
  | [], f => f []
  | none :: p, f => masked p (fun x => f (true :: x))
  | (some a) :: p, f => masked p (fun x => f (false :: x)) +
    sgn a * masked p (fun x => f (true :: x))

private theorem difference_ext (p : Plan) (f h : Word → Int)
    (he : ∀ x, x.length = p.length → f x = h x) : difference p f = difference p h := by
  induction p generalizing f h with
  | nil => exact he [] rfl
  | cons a p ih =>
    cases a with
    | none =>
      unfold difference
      apply ih
      intro x hx
      rw [he (true :: x) (by simp [hx]), he (false :: x) (by simp [hx])]
    | some a =>
      unfold difference
      apply ih
      intro x hx
      exact he (a :: x) (by simp [hx])

private theorem difference_add (p : Plan) (f h : Word → Int) :
    difference p (fun x => f x + h x) = difference p f + difference p h := by
  induction p generalizing f h with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | some a => exact ih _ _
    | none =>
      simp only [difference]
      rw [← ih]
      apply difference_ext
      intro x _
      omega

private theorem difference_mul (p : Plan) (f : Word → Int) (k : Int) :
    difference p (fun x => k * f x) = k * difference p f := by
  induction p generalizing f with
  | nil => rfl
  | cons a p ih =>
    cases a with
    | some a => exact ih _
    | none =>
      simp only [difference, ← ih (fun x => f (true :: x) - f (false :: x))]
      apply difference_ext
      intro x _
      simp only [Int.mul_sub]

private theorem difference_neg (p : Plan) (f : Word → Int) :
    difference p (fun x => -f x) = -difference p f := by
  simpa only [Int.neg_one_mul] using difference_mul p f (-1)

private theorem difference_sub (p : Plan) (f h : Word → Int) :
    difference p (fun x => f x - h x) = difference p f - difference p h := by
  simpa only [Int.sub_eq_add_neg, difference_neg] using
    difference_add p f (fun x => -h x)

/-- Exact signed-sum identity for all ordered mixed differences. -/
theorem difference_transform (p : Plan) (f : Word → Int) :
    difference p (fun g => transform g f) = (-2 : Int) ^ diffCount p * masked p f := by
  induction p generalizing f with
  | nil => simp [difference, diffCount, masked, transform]
  | cons a p ih =>
    cases a with
    | some a =>
      simp only [difference, transform, difference_add, difference_mul, diffCount, masked, ih]
      rw [Int.mul_add, Int.mul_left_comm _ (sgn a)]
    | none =>
      simp only [difference, transform, sgn, if_true, if_false, Bool.false_eq_true, diffCount, masked]
      have hc :
          difference p (fun x =>
            (transform x (fun z => f (false :: z)) + (-1) * transform x (fun z => f (true :: z))) -
              (transform x (fun z => f (false :: z)) + 1 * transform x (fun z => f (true :: z)))) =
          difference p (fun x => (-2) * transform x (fun z => f (true :: z))) := by
        apply difference_ext
        intro x _
        omega
      change _ = (-2 : Int) ^ (diffCount p + 1) * _
      rw [hc, difference_mul, ih, Int.pow_succ]
      ac_rfl

def moment : Nat → Nat → Int
  | 0, b => qbit b
  | n+1, b => moment n b + moment n (b+1)

private theorem moment_three (b : Nat) : moment 3 b % 2 = 0 := by
  simp only [moment, qbit]
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  have h1 : (b+1) % 4 = (b%4+1)%4 := by omega
  have h2 : (b+1+1) % 4 = (b%4+2)%4 := by omega
  have h3 : (b+1+1+1) % 4 = (b%4+3)%4 := by omega
  rcases hb with h | h | h | h <;> simp [h1, h2, h3, h]

private theorem moment_even (n b : Nat) (hn : 3 ≤ n) : moment n b % 2 = 0 := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 2
    · subst n
      exact moment_three b
    · have hl : 3 ≤ n := by omega
      have h := ih b hl
      have h' := ih (b+1) hl
      unfold moment
      omega

private theorem masked_mod (p : Plan) (f : Word → Int) (b : Nat)
    (hf : ∀ x, x.length = p.length → f x % 2 = qbit (bits x + b)) :
    masked p f % 2 = moment (freeCount p) (b + diffCount p) % 2 := by
  induction p generalizing f b with
  | nil => simpa [masked, moment, freeCount, diffCount, bits] using
      (show f [] % 2 = qbit (0+b) % 2 by
        rw [hf [] rfl]
        simp only [bits, Nat.zero_add]
        unfold qbit
        split <;> simp_all)
  | cons a p ih =>
    have h0 := ih (fun x => f (false :: x)) b (fun x hx => by
      rw [hf (false :: x) (by simp [hx])]
      simp [bits_cons, Bool.toNat])
    have h1 := ih (fun x => f (true :: x)) (b+1) (fun x hx => by
      rw [hf (true :: x) (by simp [hx])]
      congr 1
      rw [bits_cons]
      change bits x + 1 + b = bits x + (b+1)
      omega)
    cases a with
    | none =>
      have he : b + (diffCount p + 1) = b + 1 + diffCount p := by omega
      simpa only [masked, freeCount, diffCount, he] using h1
    | some a =>
      have he : b + diffCount p + 1 = b + 1 + diffCount p := by omega
      simp only [masked, freeCount, diffCount, moment, he]
      cases a <;> simp [sgn] <;> omega

theorem masked_even (p : Plan) (f : Word → Int) (hfree : 3 ≤ freeCount p)
    (hf : ∀ x, x.length = p.length → f x % 2 = w x % 2) :
    masked p f % 2 = 0 := by
  rw [masked_mod p f 0 (fun x hx => by rw [hf x hx, w_mod_eq_qbit, Nat.add_zero])]
  exact moment_even _ _ hfree

private theorem minus_two_pow (j : Nat) :
    (-2 : Int)^j = (2 : Int)^j * (-1 : Int)^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]
    calc
      (2 ^ j * (-1) ^ j : Int) * (-2) =
          (2 ^ j * (-1) ^ j : Int) * (2 * (-1)) := rfl
      _ = _ := by ac_rfl

private theorem two_pow_ne_zero (j : Nat) : (2 : Int)^j ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih => simp [Int.pow_succ, Int.mul_eq_zero, ih]

/-- If the raw Walsh coefficients are 2^j times integers, all j-th mixed
differences of those integers are even with at least three free coordinates.
This is the odd-mask degree bound 13-d at denominator 2^d. -/
theorem denominator_mask (p : Plan) (hp : p.length = 14)
    (hfree : 3 ≤ freeCount p) (f spectrum : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hscale : ∀ g ∈ labels, walsh f g = (2 : Int)^(diffCount p) * spectrum g) :
    difference p spectrum % 2 = 0 := by
  have hmem : ∀ x : Word, x.length = p.length → x ∈ labels := by
    intro x hx
    have he : x.length = 14 := hx.trans hp
    rw [labels, ← he]
    exact mem_words_of_length x
  have hd := difference_transform p f
  have hs : difference p (fun g => transform g f) =
      difference p (fun g => (2 : Int)^(diffCount p) * spectrum g) := by
    apply difference_ext
    intro x hx
    rw [transform_eq_walsh x (hmem x hx)]
    exact hscale x (hmem x hx)
  rw [hs, difference_mul, minus_two_pow, Int.mul_assoc] at hd
  have he := Int.eq_of_mul_eq_mul_left (two_pow_ne_zero (diffCount p)) hd
  rw [he, Int.mul_emod, masked_even p f hfree (fun x hx => hpar x (hmem x hx))]
  simp

#print axioms bent_parity
#print axioms denominator_mask


private theorem fixed_length (g : Word) : (g.map some).length = g.length := by simp

private theorem fixed_counts (g : Word) :
    diffCount (g.map some) = 0 ∧ freeCount (g.map some) = g.length := by
  induction g with
  | nil => simp [diffCount, freeCount]
  | cons a g ih => simp [diffCount, freeCount, ih.1, ih.2]

private theorem difference_fixed (g : Word) (f : Word → Int) :
    difference (g.map some) f = f g := by
  induction g generalizing f with
  | nil => rfl
  | cons a g ih => exact ih _

theorem raw_walsh_even (f : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2) (g : Word) (hg : g ∈ labels) :
    walsh f g % 2 = 0 := by
  have hl : (g.map some : Plan).length = 14 := by
    rw [fixed_length, mem_words_length hg]
  have hf : 3 ≤ freeCount (g.map some) := by
    rw [(fixed_counts g).2, mem_words_length hg]
    decide
  have h := denominator_mask (g.map some) hl hf f (walsh f) hpar (fun x _ => by
    simp [(fixed_counts g).1])
  simpa only [difference_fixed] using h

private theorem parity_constant (n : Nat) (f : Word → Int)
    (hd : ∀ p : Plan, p.length = n → diffCount p = 1 → difference p f % 2 = 0) :
    ∀ x y : Word, x.length = n → y.length = n → f x % 2 = f y % 2 := by
  induction n generalizing f with
  | zero => intro x y hx hy; cases x <;> cases y <;> simp_all
  | succ n ih =>
    intro x y hx hy
    cases x with
    | nil => simp at hx
    | cons a x =>
      cases y with
      | nil => simp at hy
      | cons b y =>
        simp only [List.length_cons, Nat.succ.injEq] at hx hy
        have ha := ih (fun z => f (a::z)) (fun p hp hc => by
          exact hd (some a :: p) (by simp [hp]) hc) x y hx hy
        have hb := hd (none :: y.map some) (by simp [hy]) (by simp [diffCount, (fixed_counts y).1])
        change difference (y.map some) (fun z => f (true :: z) - f (false :: z)) % 2 = 0 at hb
        rw [difference_fixed] at hb
        change f (a :: x) % 2 = f (a :: y) % 2 at ha
        cases a <;> cases b <;> omega

/-- A 2^13 denominator spectrum has either no odd atoms, or every atom odd. -/
theorem denominator13_uniform_mask (f spectrum : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hscale : ∀ x ∈ labels, walsh f x = 2 * spectrum x) :
    ∀ g h : Word, g ∈ labels → h ∈ labels → spectrum g % 2 = spectrum h % 2 := by
  have hd : ∀ p : Plan, p.length = 14 → diffCount p = 1 → difference p spectrum % 2 = 0 := by
    intro p hp hc
    have hf := plan_length p
    apply denominator_mask p hp (by omega) f spectrum hpar
    intro x hx
    rw [hc]
    exact hscale x hx
  intro g h hg hh
  exact parity_constant _ _ hd g h (mem_words_length hg) (mem_words_length hh)

/-- If the least denominator is 2^13, every Walsh mass contains the common
uniform mass-two baseline. This theorem does not exclude the baseline. -/
theorem denominator13_mass_two_baseline (f spectrum : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hscale : ∀ x ∈ labels, walsh f x = 2 * spectrum x)
    (hpos : ∀ x ∈ labels, 0 ≤ walsh f x)
    (hodd : ∃ x ∈ labels, spectrum x % 2 = 1) :
    ∀ g ∈ labels, 2 ≤ walsh f g := by
  obtain ⟨x, hx, hodd⟩ := hodd
  intro g hg
  have hp := denominator13_uniform_mask f spectrum hpar hscale g x hg hx
  have hh := hpos g hg
  rw [hscale g hg] at hh ⊢
  omega

#print axioms raw_walsh_even
#print axioms denominator13_mass_two_baseline


/-- Evaluate a linear expression in a Boolean word. -/
def bitLinear : List Int → Word → Int
  | c :: cs, a :: x => (if a then c else 0) + bitLinear cs x
  | _, _ => 0

private theorem affine_of_order_two (n : Nat) (f : Word → Int)
    (hd : ∀ p : Plan, p.length = n → diffCount p = 2 → difference p f % 2 = 0) :
    ∃ b : Int, ∃ cs : List Int, cs.length = n ∧
      ∀ x : Word, x.length = n → f x % 2 = (b + bitLinear cs x) % 2 := by
  induction n generalizing f with
  | zero =>
    refine ⟨f [], [], rfl, ?_⟩
    intro x hx
    cases x <;> simp_all [bitLinear]
  | succ n ih =>
    have htail := ih (fun x => f (false :: x)) (fun p hp hc => by
      exact hd (some false :: p) (by simp [hp]) hc)
    obtain ⟨b, cs, hcs, hp⟩ := htail
    let z : Word := List.replicate n false
    let δ : Word → Int := fun x => f (true :: x) - f (false :: x)
    have hconst := parity_constant n δ (fun p hl hc => by
      exact hd (none :: p) (by simp [hl]) (by simp [diffCount, hc]))
    refine ⟨b, δ z :: cs, by simp [hcs], ?_⟩
    intro x hx
    cases x with
    | nil => simp at hx
    | cons a x =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      have he := hp x hx
      change f (false :: x) % 2 = (b + bitLinear cs x) % 2 at he
      have hδ := hconst x z hx (by simp [z])
      change (f (true :: x) - f (false :: x)) % 2 = δ z % 2 at hδ
      cases a <;> simp [bitLinear] <;> omega

/-- At denominator 2^12, the odd coefficients are described by one affine
Boolean function, including the two constant cases. -/
theorem denominator12_affine_mask (f spectrum : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hscale : ∀ x ∈ labels, walsh f x = 4 * spectrum x) :
    ∃ b : Int, ∃ cs : List Int, cs.length = 14 ∧
      ∀ g ∈ labels, spectrum g % 2 = (b + bitLinear cs g) % 2 := by
  have hd : ∀ p : Plan, p.length = 14 → diffCount p = 2 → difference p spectrum % 2 = 0 := by
    intro p hp hc
    have hf := plan_length p
    apply denominator_mask p hp (by omega) f spectrum hpar
    intro x hx
    rw [hc]
    exact hscale x hx
  obtain ⟨b, cs, hcs, h⟩ := affine_of_order_two 14 spectrum hd
  exact ⟨b, cs, hcs, fun g hg => h g (mem_words_length hg)⟩

#print axioms denominator12_affine_mask


def xorWord : Word → Word → Word
  | a :: xs, b :: ys => xor a b :: xorWord xs ys
  | _, _ => []

theorem xorWord_length (x y : Word) (h : x.length = y.length) :
    (xorWord x y).length = x.length := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [xorWord]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y => simp only [List.length_cons, Nat.succ.injEq] at h
                  simp [xorWord, ih y h]

theorem chi_symm (x y : Word) : χ x y = χ y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y =>
      simp only [χ, dot, Bool.and_comm]
      exact congrArg (fun t => sgn (xor (a && b) t)) (by
        -- It is slightly easier to establish the dot equality directly.
        exact (by
          have he := ih y
          unfold χ sgn at he
          cases hx : dot x y <;> cases hy : dot y x <;> simp_all) :
          dot x y = dot y x)

theorem chi_xorWord (x a b : Word) (h : a.length = b.length) :
    χ (xorWord a b) x = χ a x * χ b x := by
  induction x generalizing a b with
  | nil => cases a <;> cases b <;> rfl
  | cons c x ih =>
    cases a with
    | nil => cases b with
             | nil => rfl
             | cons b y => simp at h
    | cons a y =>
      cases b with
      | nil => simp at h
      | cons b z =>
        simp only [List.length_cons, Nat.succ.injEq] at h
        have he := ih y z h
        cases a <;> cases b <;> cases c <;>
          simp only [χ, xorWord, dot, Bool.false_and, Bool.true_and,
            Bool.false_xor, Bool.true_xor, sgn_xor, sgn] at he ⊢ <;>
          cases h1 : dot y x <;> cases h2 : dot z x <;> cases h3 : dot (xorWord y z) x <;>
          simp_all

def S (l : List α) (f : α → Int) : Int := (l.map f).sum

private theorem S_add (l : List α) (f g : α → Int) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons x l ih =>
    simp only [S, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; omega

private theorem S_mul (l : List α) (f : α → Int) (k : Int) :
    S l (fun x => k * f x) = k * S l f := sum_scale l f k

private theorem S_congr (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x = g x) :
    S l f = S l g := congrArg List.sum (List.map_congr_left h)

private theorem S_le (l : List α) (f g : α → Int) (h : ∀ x ∈ l, f x ≤ g x) :
    S l f ≤ S l g := by
  induction l with
  | nil => simp [S]
  | cons x l ih =>
    have hx := h x (by simp)
    have he := ih (fun y hy => h y (by simp [hy]))
    change f x + S l f ≤ g x + S l g
    omega

private theorem S_swap (l : List α) (m : List β) (f : α → β → Int) :
    S l (fun x => S m (f x)) = S m (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil =>
    change 0 = S m (fun _ => 0)
    simpa using (S_mul m (fun _ => (1 : Int)) 0).symm
  | cons x l ih =>
    change S m (f x) + S l (fun x => S m (f x)) =
      S m (fun y => f x y + S l (fun t => f t y))
    rw [S_add, ih]

private theorem S_prod (l : List α) (m : List β) (f : α → Int) (g : β → Int) :
    S l f * S m g = S l (fun x => S m (fun y => f x * g y)) := by
  calc
    _ = S m g * S l f := Int.mul_comm _ _
    _ = S l (fun x => S m g * f x) := (S_mul l f _).symm
    _ = _ := by
      apply S_congr
      intro x _
      rw [S_mul, Int.mul_comm]

def parityPhase (x : Word) : Int := sgn (decide (w x % 2 = 1))

def correlation (a : Word → Int) : Int :=
  S labels (fun x => parityPhase x * (walsh a x * walsh a x))

/-- Exact expansion of the bent-weighted quadratic expression. -/
theorem corr_expand (a : Word → Int) :
    correlation a =
      S labels (fun y => S labels (fun z => a y * a z * walsh parityPhase (xorWord y z))) := by
  calc
    correlation a =
        S labels (fun x => S labels (fun y => S labels (fun z =>
          parityPhase x * ((a y * χ x y) * (a z * χ x z))))) := by
      unfold correlation
      apply S_congr
      intro x _
      change parityPhase x * (S labels (fun y => a y * χ x y) *
        S labels (fun z => a z * χ x z)) = _
      rw [S_prod, ← S_mul]
      apply S_congr
      intro y _
      exact (S_mul labels (fun z => (a y * χ x y) * (a z * χ x z)) (parityPhase x)).symm
    _ = S labels (fun y => S labels (fun z => S labels (fun x =>
          parityPhase x * ((a y * χ x y) * (a z * χ x z))))) := by
      rw [S_swap]
      apply S_congr
      intro y _
      exact S_swap _ _ _
    _ = _ := by
      apply S_congr
      intro y hy
      apply S_congr
      intro z hz
      change _ = a y * a z * S labels (fun x => parityPhase x * χ (xorWord y z) x)
      rw [← S_mul]
      apply S_congr
      intro x _
      have hl : y.length = z.length := (mem_words_length hy).trans (mem_words_length hz).symm
      rw [chi_symm x y, chi_symm x z, chi_xorWord x y z hl]
      ac_rfl

/-- The 128 bound with nonnegative integer (or integer-scaled) weights.
A scaled bound on the normalized moments follows by cancellation. -/
theorem correlation_bound (a : Word → Int) (ha : ∀ x ∈ labels, 0 ≤ a x) :
    (-128) * (S labels a * S labels a) ≤ correlation a ∧
      correlation a ≤ 128 * (S labels a * S labels a) := by
  have hc (k : Int) :
      k * (S labels a * S labels a) =
        S labels (fun y => S labels (fun z => a y * a z * k)) := by
    rw [S_prod, ← S_mul]
    apply S_congr
    intro y _
    rw [← S_mul]
    apply S_congr
    intro z _
    exact Int.mul_comm _ _
  rw [corr_expand, hc (-128), hc 128]
  constructor
  · apply S_le
    intro y hy
    apply S_le
    intro z hz
    have hlen := xorWord_length y z ((mem_words_length hy).trans (mem_words_length hz).symm)
    have hm : xorWord y z ∈ labels := by
      have h := (hlen.trans (mem_words_length hy))
      rw [labels, ← h]
      exact mem_words_of_length _
    have h := bent_parity _ hm
    change walsh parityPhase (xorWord y z) = 128 ∨
      walsh parityPhase (xorWord y z) = -128 at h
    have hn : 0 ≤ a y * a z := Int.mul_nonneg (ha y hy) (ha z hz)
    apply Int.mul_le_mul_of_nonneg_left _ hn
    omega
  · apply S_le
    intro y hy
    apply S_le
    intro z hz
    have hlen := xorWord_length y z ((mem_words_length hy).trans (mem_words_length hz).symm)
    have hm : xorWord y z ∈ labels := by
      have h := (hlen.trans (mem_words_length hy))
      rw [labels, ← h]
      exact mem_words_of_length _
    have h := bent_parity _ hm
    change walsh parityPhase (xorWord y z) = 128 ∨
      walsh parityPhase (xorWord y z) = -128 at h
    have hn : 0 ≤ a y * a z := Int.mul_nonneg (ha y hy) (ha z hz)
    apply Int.mul_le_mul_of_nonneg_left _ hn
    omega

#print axioms correlation_bound


/-- Applying the unnormalized Walsh transform twice multiplies by the size
of the cube. This proof does not enumerate all coefficient pairs. -/
theorem transform_involution (x : Word) (f : Word → Int) :
    transform x (fun g => transform g f) = (2 : Int)^x.length * f x := by
  induction x generalizing f with
  | nil => simp [transform]
  | cons a x ih =>
    let f₀ : Word → Int := fun g => f (false :: g)
    let f₁ : Word → Int := fun g => f (true :: g)
    change
      transform x (fun g => transform g f₀ + sgn false * transform g f₁) +
        sgn a * transform x (fun g => transform g f₀ + sgn true * transform g f₁) =
      2^(x.length+1) * f (a :: x)
    rw [transform_add, transform_add, transform_mul, transform_mul,
        ih f₀, ih f₁, Int.pow_succ]
    cases a <;> simp [sgn, f₀, f₁, Int.add_mul, Int.mul_assoc, Int.mul_left_comm] <;>
      omega

theorem walsh_involution (f : Word → Int) (g : Word) (hg : g ∈ labels) :
    walsh (walsh f) g = 16384 * f g := by
  have hl : g.length = 14 := mem_words_length hg
  rw [← transform_eq_walsh g hg]
  have he : transform g (walsh f) = transform g (fun x => transform x f) := by
    apply transform_ext
    intro x hx
    have hm : x ∈ labels := by
      have h := hx.trans hl
      rw [labels, ← h]
      exact mem_words_of_length x
    exact (transform_eq_walsh x hm f).symm
  rw [he, transform_involution, hl]
  rfl

/-- Applying the bent estimate to the raw coefficients of F.
This is the unnormalized, exact-integer version of the correlation estimate. -/
theorem raw_correlation_bound (f : Word → Int)
    (hp : ∀ g ∈ labels, 0 ≤ walsh f g) :
    (-128) * (S labels (walsh f) * S labels (walsh f)) ≤
      S labels (fun x => parityPhase x * ((16384 * f x) * (16384 * f x))) ∧
      S labels (fun x => parityPhase x * ((16384 * f x) * (16384 * f x))) ≤
        128 * (S labels (walsh f) * S labels (walsh f)) := by
  have hc := correlation_bound (walsh f) hp
  have he : correlation (walsh f) =
      S labels (fun x => parityPhase x * ((16384 * f x) * (16384 * f x))) := by
    unfold correlation
    apply S_congr
    intro x hx
    simp only [walsh_involution f x hx]
  rwa [he] at hc

#print axioms walsh_involution
#print axioms raw_correlation_bound


private def zeroWord : Word := List.replicate 14 false

private theorem zeroWord_mem : zeroWord ∈ labels := by
  have h : zeroWord.length = 14 := by decide
  rw [labels, ← h]
  exact mem_words_of_length _

private theorem chi_zeroWord (x : Word) : χ zeroWord x = 1 := by
  rw [chi_symm]
  have h : bits zeroWord = 0 := by decide
  simp [χ, dot_of_zero_bits x zeroWord h, sgn]

private theorem walsh_at_zero (f : Word → Int) : walsh f zeroWord = S labels f := by
  unfold walsh S
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp [chi_zeroWord]

/-- Sum of the raw spectrum: this is 6 after dividing by 16384. -/
theorem total_raw_mass (f : Word → Int)
    (h0 : ∀ x ∈ labels, bits x = 0 → f x = 6) :
    S labels (walsh f) = 98304 := by
  have h := walsh_involution f zeroWord zeroWord_mem
  rw [walsh_at_zero, h0 _ zeroWord_mem (by decide)] at h
  exact h

/-- The exact square-correlation estimate used at mass six in the notebook. -/
theorem bent_energy_4608 (f : Word → Int)
    (h0 : ∀ x ∈ labels, bits x = 0 → f x = 6)
    (hp : ∀ g ∈ labels, 0 ≤ walsh f g) :
    -4608 ≤ S labels (fun x => parityPhase x * (f x * f x)) ∧
      S labels (fun x => parityPhase x * (f x * f x)) ≤ 4608 := by
  have h := raw_correlation_bound f hp
  have he : S labels (fun x => parityPhase x * ((16384 * f x) * (16384 * f x))) =
      268435456 * S labels (fun x => parityPhase x * (f x * f x)) := by
    rw [← S_mul]
    apply S_congr
    intro x _
    change parityPhase x * ((16384 * f x) * (16384 * f x)) =
      (16384 * 16384) * (parityPhase x * (f x * f x))
    ac_rfl
  rw [he, total_raw_mass f h0] at h
  omega

theorem sum_ones (xs : List α) : S xs (fun _ => 1) = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change 1 + S xs (fun _ => 1) = ((xs.length + 1 : Nat) : Int)
    omega

theorem words_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => decide
  | succ n ih => simp [words, ih, Nat.pow_succ]; omega

theorem parityPhase_as_qbit (x : Word) :
    parityPhase x = 1 - 2 * qbit (bits x) := by
  unfold parityPhase
  rw [w_mod_eq_qbit]
  unfold qbit
  split <;> decide

/-- The number of labels of odd prescribed parity is at least 8128, as
certified by the zero-frequency bent coefficient and the cube count. -/
theorem odd_count_at_least_8128 : 8128 ≤ S labels (fun x => qbit (bits x)) := by
  have hb := bent_parity zeroWord zeroWord_mem
  change walsh parityPhase zeroWord = 128 ∨ walsh parityPhase zeroWord = -128 at hb
  rw [walsh_at_zero] at hb
  have hsum : S labels parityPhase = 16384 - 2*S labels (fun x => qbit (bits x)) := by
    calc
      _ = S labels (fun x => 1 + (-2) * qbit (bits x)) := by
        apply S_congr
        intro x _
        rw [parityPhase_as_qbit]
        omega
      _ = _ := by
        rw [S_add, S_mul, sum_ones]
        unfold labels
        rw [words_count]
        omega
  omega

#print axioms bent_energy_4608
#print axioms odd_count_at_least_8128

theorem corr_expand_for (phase a : Word → Int) :
    S labels (fun x => phase x * (walsh a x * walsh a x)) =
      S labels (fun y => S labels (fun z => a y * a z * walsh phase (xorWord y z))) := by
  calc
    S labels (fun x => phase x * (walsh a x * walsh a x)) =
        S labels (fun x => S labels (fun y => S labels (fun z =>
          phase x * ((a y * χ x y) * (a z * χ x z))))) := by
      apply S_congr
      intro x _
      change phase x * (S labels (fun y => a y * χ x y) *
        S labels (fun z => a z * χ x z)) = _
      rw [S_prod, ← S_mul]
      apply S_congr
      intro y _
      exact (S_mul labels (fun z => (a y * χ x y) * (a z * χ x z)) (phase x)).symm
    _ = S labels (fun y => S labels (fun z => S labels (fun x =>
          phase x * ((a y * χ x y) * (a z * χ x z))))) := by
      rw [S_swap]
      apply S_congr
      intro y _
      exact S_swap _ _ _
    _ = _ := by
      apply S_congr
      intro y hy
      apply S_congr
      intro z hz
      change _ = a y * a z * S labels (fun x => phase x * χ (xorWord y z) x)
      rw [← S_mul]
      apply S_congr
      intro x _
      have hl : y.length = z.length := (mem_words_length hy).trans (mem_words_length hz).symm
      rw [chi_symm x y, chi_symm x z, chi_xorWord x y z hl]
      ac_rfl

private theorem correlation_bound_for (phase a : Word → Int)
    (ha : ∀ x ∈ labels, 0 ≤ a x)
    (hb : ∀ x ∈ labels, walsh phase x = 128 ∨ walsh phase x = -128) :
    (-128) * (S labels a * S labels a) ≤ S labels (fun x => phase x * (walsh a x * walsh a x)) ∧
      S labels (fun x => phase x * (walsh a x * walsh a x)) ≤ 128 * (S labels a * S labels a) := by
  have hc (k : Int) :
      k * (S labels a * S labels a) =
        S labels (fun y => S labels (fun z => a y * a z * k)) := by
    rw [S_prod, ← S_mul]
    apply S_congr
    intro y _
    rw [← S_mul]
    apply S_congr
    intro z _
    exact Int.mul_comm _ _
  rw [corr_expand_for, hc (-128), hc 128]
  constructor
  · apply S_le
    intro y hy
    apply S_le
    intro z hz
    have hlen := xorWord_length y z ((mem_words_length hy).trans (mem_words_length hz).symm)
    have hm : xorWord y z ∈ labels := by
      have h := (hlen.trans (mem_words_length hy))
      rw [labels, ← h]
      exact mem_words_of_length _
    have h := hb _ hm
    have hn : 0 ≤ a y * a z := Int.mul_nonneg (ha y hy) (ha z hz)
    apply Int.mul_le_mul_of_nonneg_left _ hn
    omega
  · apply S_le
    intro y hy
    apply S_le
    intro z hz
    have hlen := xorWord_length y z ((mem_words_length hy).trans (mem_words_length hz).symm)
    have hm : xorWord y z ∈ labels := by
      have h := (hlen.trans (mem_words_length hy))
      rw [labels, ← h]
      exact mem_words_of_length _
    have h := hb _ hm
    have hn : 0 ≤ a y * a z := Int.mul_nonneg (ha y hy) (ha z hz)
    apply Int.mul_le_mul_of_nonneg_left _ hn
    omega



private theorem bent_twist (t : Word) (ht : t ∈ labels) (g : Word) (hg : g ∈ labels) :
    walsh (fun x => parityPhase x * χ t x) g = 128 ∨
    walsh (fun x => parityPhase x * χ t x) g = -128 := by
  have he : walsh (fun x => parityPhase x * χ t x) g =
      walsh parityPhase (xorWord t g) := by
    unfold walsh
    apply S_congr
    intro x _
    rw [chi_xorWord x t g ((mem_words_length ht).trans (mem_words_length hg).symm),
      Int.mul_assoc]
  rw [he]
  have hlen := xorWord_length t g ((mem_words_length ht).trans (mem_words_length hg).symm)
  have h : xorWord t g ∈ labels := by
    rw [labels, ← hlen.trans (mem_words_length ht)]
    exact mem_words_of_length _
  exact bent_parity _ h

theorem total_raw_mass_diagonal (f : Word → Int) :
    S labels (walsh f) = 16384 * f zeroWord := by
  have h := walsh_involution f zeroWord zeroWord_mem
  rwa [walsh_at_zero] at h

/-- Sharp-for-this-method twisted bent-energy bound at arbitrary
diagonal, in exact integers. Includes all hyperplane selectors. -/
theorem twisted_bent_energy (f : Word → Int)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x) (t : Word) (ht : t ∈ labels) :
    (-128) * (f zeroWord * f zeroWord) ≤
      S labels (fun x => parityPhase x * χ t x * (f x * f x)) ∧
    S labels (fun x => parityPhase x * χ t x * (f x * f x)) ≤
      128 * (f zeroWord * f zeroWord) := by
  have h := correlation_bound_for (fun x => parityPhase x * χ t x) (walsh f) hp
    (bent_twist t ht)
  have H : S labels (fun x => parityPhase x * χ t x * (walsh (walsh f) x * walsh (walsh f) x)) =
      268435456 * S labels (fun x => parityPhase x * χ t x * (f x * f x)) := by
    rw [← S_mul]
    apply S_congr
    intro x hx
    rw [walsh_involution f x hx]
    change _ = (16384 * 16384) * (parityPhase x * χ t x * (f x * f x))
    ac_rfl
  rw [H, total_raw_mass_diagonal] at h
  have hfac : (16384 * f zeroWord) * (16384 * f zeroWord) =
      268435456 * (f zeroWord * f zeroWord) := by
    change _ = (16384 * 16384) * (f zeroWord * f zeroWord)
    ac_rfl
  rw [hfac] at h
  omega

#print axioms twisted_bent_energy


private theorem constant_transform_vanishes (g : Word) (hn : 0 < bits g) :
    transform g (fun _ => 1) = 0 := by
  induction g with
  | nil => simp [bits] at hn
  | cons a g ih =>
    cases a
    · have h : 0 < bits g := by simpa [bits] using hn
      simp [transform, sgn, ih h]
    · simp [transform, sgn]
      omega

theorem nontrivial_character_sum (t : Word) (ht : t ∈ labels) (hn : 0 < bits t) :
    S labels (χ t) = 0 := by
  have h := constant_transform_vanishes t hn
  rw [transform_eq_walsh _ ht] at h
  simpa [walsh, S] using h

private theorem scaled_odd_coset_count (t : Word) (ht : t ∈ labels) (hn : 0 < bits t)
    (side : Bool) :
    4032 ≤ S labels (fun x => if χ t x = sgn side ∧ w x % 2 = 1 then 1 else 0) := by
  have H : 4 * S labels (fun x => if χ t x = sgn side ∧ w x % 2 = 1 then 1 else 0) =
      S labels (fun x => (1 - parityPhase x) +
        sgn side * (χ t x + -(parityPhase x * χ t x))) := by
    rw [← S_mul]
    apply S_congr
    intro x _
    unfold parityPhase χ sgn
    cases side <;> cases h : dot t x <;> by_cases p : w x % 2 = 1 <;> simp [h,p]
  have h1 : S labels parityPhase = 128 ∨ S labels parityPhase = -128 := by
    have h := bent_parity zeroWord zeroWord_mem
    change walsh parityPhase zeroWord = 128 ∨ walsh parityPhase zeroWord = -128 at h
    simpa only [walsh_at_zero] using h
  have h2 : S labels (fun x => parityPhase x * χ t x) = 128 ∨
      S labels (fun x => parityPhase x * χ t x) = -128 := by
    have h := bent_parity t ht
    exact h
  have hneg (f : Word → Int) :
      S labels (fun x => -f x) = -S labels f := by
    have h := S_mul labels f (-1)
    simpa using h
  have hmain :
      S labels (fun x => (1 - parityPhase x) + sgn side * (χ t x + -(parityPhase x * χ t x))) =
      16384 - S labels parityPhase - sgn side * S labels (fun x => parityPhase x * χ t x) := by
    simp only [Int.sub_eq_add_neg, S_add, S_mul, hneg, sum_ones, nontrivial_character_sum t ht hn,
      Int.zero_add, Int.mul_neg]
    have hlen : (labels.length : Int) = 16384 := by
      rw [labels, words_count]
      rfl
    rw [hlen]
  rw [hmain] at H
  cases side <;> simp only [sgn, Bool.false_eq_true, if_false, Bool.true_eq, if_true] at H ⊢ <;> omega

private theorem int_square_positive (a : Int) (ha : a ≠ 0) : 1 ≤ a*a := by
  have hm : (a-1)*(a+1) = a*a-1 := by
    rw [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  by_cases h : 1 ≤ a
  · have h' := Int.mul_nonneg (a := a-1) (b := a+1) (by omega) (by omega)
    omega
  · have h' := Int.mul_nonneg_of_nonpos_of_nonpos (a := a-1) (b := a+1) (by omega) (by omega)
    omega

/-- Every nontrivial dual hyperplane side contains an even point
where the diagonal-four kernel is nonzero. Combined with the
small-half structure lemma, this is the spanning step of quarter
integrality. -/
theorem diagonal_four_even_in_each_side (f : Word → Int)
    (hf : f zeroWord = 4)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (t : Word) (ht : t ∈ labels) (hn : 0 < bits t) (side : Bool) :
    ∃ x ∈ labels, χ t x = sgn side ∧ w x % 2 = 0 ∧ f x ≠ 0 := by
  classical
  by_cases h : ∃ x ∈ labels, χ t x = sgn side ∧ w x % 2 = 0 ∧ f x ≠ 0
  · exact h
  have hf0 (x : Word) (hx : x ∈ labels) (htx : χ t x = sgn side) (hw : w x % 2 = 0) :
      f x = 0 := by
    by_cases hh : f x = 0
    · exact hh
    · exact False.elim (h ⟨x,hx,htx,hw,hh⟩)
  let E := S labels (fun x => if χ t x = sgn side then parityPhase x * (f x * f x) else 0)
  let C := S labels (fun x => if χ t x = sgn side ∧ w x % 2 = 1 then 1 else 0)
  have hEC : E ≤ -C := by
    have hneg : -C = S labels (fun x => (-1) * (if χ t x = sgn side ∧ w x % 2 = 1 then 1 else 0)) := by
      rw [S_mul, Int.neg_one_mul]
    rw [hneg]
    apply S_le
    intro x hx
    by_cases htx : χ t x = sgn side
    · by_cases hw : w x % 2 = 1
      · have he := hpar x hx
        have hq : f x ≠ 0 := by omega
        have hb := int_square_positive (f x) hq
        simp [htx, hw, parityPhase, sgn]
        omega
      · have hw0 : w x % 2 = 0 := by omega
        simp [htx, hw, hf0 x hx htx hw0]
    · simp [htx]
  have t0 := twisted_bent_energy f hp zeroWord zeroWord_mem
  have ts := twisted_bent_energy f hp t ht
  simp only [hf, chi_zeroWord, Int.mul_one] at t0 ts
  have hsum : 2 * E =
      S labels (fun x => parityPhase x * (f x * f x)) +
      sgn side * S labels (fun x => parityPhase x * χ t x * (f x * f x)) := by
    rw [← S_mul labels _ (sgn side), ← S_add]
    unfold E
    rw [← S_mul]
    apply S_congr
    intro x _
    unfold χ sgn
    cases side <;> cases hd : dot t x <;> simp [hd, Int.neg_mul] <;> omega
  have hC : 4032 ≤ C := scaled_odd_coset_count t ht hn side
  cases side <;> simp [sgn] at hsum <;> omega

#print axioms diagonal_four_even_in_each_side


private theorem S_zero_of_pointwise_nonneg {A : Type} (l : List A) (m : A → Int)
    (hp : ∀ a ∈ l, 0 ≤ m a) (hz : S l m = 0) :
    ∀ a ∈ l, m a = 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have ht (x : A) (hx : x ∈ l) : 0 ≤ m x := hp x (List.mem_cons_of_mem _ hx)
    have hsum : 0 ≤ S l m := by
      have h := S_le l (fun _ => 0) m ht
      have he : S l (fun _ => 0) = 0 := by
        simpa only [Int.zero_mul] using S_mul l (fun _ => 1) 0
      rwa [he] at h
    have hb := hp b (by simp)
    change m b + S l m = 0 at hz
    have h0 : m b = 0 := by omega
    have ht0 : S l m = 0 := by omega
    intro a ha
    rcases List.mem_cons.mp ha with he | he
    · rwa [he]
    · exact ih ht ht0 a he

theorem pd_bound_at_diagonal (f : Word → Int)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x) (t : Word) (ht : t ∈ labels) :
    -f zeroWord ≤ f t ∧ f t ≤ f zeroWord := by
  have hm := total_raw_mass_diagonal f
  have hW := walsh_involution f t ht
  have hhi : walsh (walsh f) t ≤ S labels (walsh f) := by
    apply S_le
    intro a ha
    rcases chi_cases t a with h | h <;> rw [h] <;> have hs := hp a ha <;> omega
  have hlo : -S labels (walsh f) ≤ walsh (walsh f) t := by
    rw [← Int.neg_one_mul, ← S_mul]
    apply S_le
    intro a ha
    rcases chi_cases t a with h | h <;> rw [h] <;> have hs := hp a ha <;> omega
  rw [hm, hW] at hhi hlo
  omega

private theorem saturation_on_support (f : Word → Int)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x) (t : Word) (ht : t ∈ labels)
    (b : Bool) (hs : f t = sgn b * f zeroWord) :
    ∀ a ∈ labels, 0 < walsh f a → χ t a = sgn b := by
  let n := fun a : Word => walsh f a + (-sgn b) * (walsh f a * χ t a)
  have hn : ∀ a ∈ labels, 0 ≤ n a := by
    intro a ha
    have hpos := hp a ha
    rcases chi_cases t a with h | h <;> cases b <;> simp [n, h, sgn] <;> omega
  have hn0 : S labels n = 0 := by
    change S labels (fun a => walsh f a + (-sgn b) * (walsh f a * χ t a)) = 0
    rw [S_add, S_mul, total_raw_mass_diagonal]
    change 16384 * f zeroWord + -sgn b * walsh (walsh f) t = 0
    rw [walsh_involution f t ht, hs]
    cases b <;> simp [sgn] <;> omega
  have hc := S_zero_of_pointwise_nonneg labels n hn hn0
  intro a ha hp'
  have hh := hc a ha
  change walsh f a + (-sgn b) * (walsh f a * χ t a) = 0 at hh
  rcases chi_cases t a with h | h <;> cases b <;> simp [h, sgn] at hh ⊢ <;> omega

private theorem xor_mem {x t : Word} (hx : x ∈ labels) (ht : t ∈ labels) :
    xorWord x t ∈ labels := by
  have hx' := mem_words_length hx
  have ht' := mem_words_length ht
  have hl := (xorWord_length x t (hx'.trans ht'.symm)).trans hx'
  simpa only [labels, hl] using mem_words_of_length (xorWord x t)

theorem pd_saturated_translate (f : Word → Int)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x) (t : Word) (ht : t ∈ labels)
    (b : Bool) (hs : f t = sgn b * f zeroWord) (x : Word) (hx : x ∈ labels) :
    f (xorWord x t) = sgn b * f x := by
  have hA : walsh (walsh f) (xorWord x t) = sgn b * walsh (walsh f) x := by
    change S labels (fun a => walsh f a * χ (xorWord x t) a) =
      sgn b * S labels (fun a => walsh f a * χ x a)
    rw [← S_mul]
    apply S_congr
    intro a ha
    rw [chi_xorWord a x t ((mem_words_length hx).trans (mem_words_length ht).symm)]
    by_cases h0 : walsh f a = 0
    · simp [h0]
    · have hpos := hp a ha
      rw [saturation_on_support f hp t ht b hs a ha (by omega)]
      ac_rfl
  rw [walsh_involution f _ (xor_mem hx ht), walsh_involution f _ hx, Int.mul_left_comm (sgn b)] at hA
  omega

#print axioms pd_bound_at_diagonal
#print axioms pd_saturated_translate


private theorem transform_translate (g t : Word) (hl : g.length = t.length)
    (f : Word → Int) :
    transform g (fun x => f (xorWord x t)) = χ g t * transform g f := by
  induction g generalizing t f with
  | nil => cases t <;> simp_all [transform, xorWord, χ, dot, sgn]
  | cons a g ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have he : g.length = t.length := by simpa using hl
      change transform g (fun x => f (xor false b :: xorWord x t)) +
        sgn a * transform g (fun x => f (xor true b :: xorWord x t)) =
        χ (a::g) (b::t) * (transform g (fun x => f (false::x)) +
          sgn a * transform g (fun x => f (true::x)))
      rw [ih t he (fun x => f (xor false b :: x)),
        ih t he (fun x => f (xor true b :: x))]
      have hc : χ (a::g) (b::t) = sgn (a && b) * χ g t := by
        simp [χ, dot, sgn_xor]
      rw [hc]
      cases a <;> cases b <;> simp [sgn, Int.mul_add, Int.mul_neg, Int.neg_mul] <;> omega

private theorem dot_false_left (n : Nat) (t : Word) :
    dot (List.replicate n false) t = false := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => cases t <;> simp [List.replicate_succ, dot, ih]

private theorem exists_negative_character (t : Word) (ht : 0 < bits t) :
    ∃ g : Word, g.length = t.length ∧ dot g t = true := by
  induction t with
  | nil => simp [bits] at ht
  | cons a t ih =>
    cases a
    · have ht' : 0 < bits t := by simpa [bits] using ht
      obtain ⟨g,hl,hg⟩ := ih ht'
      exact ⟨false::g, by simp [hl], by simp [dot,hg]⟩
    · exact ⟨true::List.replicate t.length false, by simp,
        by simp [dot, dot_false_left]⟩

/-- Nonzero directions cannot saturate a bent-parity positive definite
kernel. Translation invariance would force a bent Walsh entry to vanish. -/
theorem pd_bent_no_saturation (f : Word → Int)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (t : Word) (ht : t ∈ labels) (ht0 : 0 < bits t) (b : Bool) :
    f t ≠ sgn b * f zeroWord := by
  intro hsat
  obtain ⟨g,hl,hd⟩ := exists_negative_character t ht0
  have hg : g ∈ labels := by
    simpa only [labels, hl.trans (mem_words_length ht)] using mem_words_of_length g
  have hpInv (x : Word) (hx : x ∈ labels) : parityPhase (xorWord x t) = parityPhase x := by
    have he := pd_saturated_translate f hp t ht b hsat x hx
    have p₀ := hpar x hx
    have p₁ := hpar _ (xor_mem hx ht)
    have p₂ : w (xorWord x t) % 2 = w x % 2 := by
      cases b <;> simp [sgn] at he <;> omega
    unfold parityPhase
    rw [p₂]
  have he := transform_translate g t hl parityPhase
  have hs : transform g (fun x => parityPhase (xorWord x t)) = transform g parityPhase := by
    apply transform_ext
    intro x hx
    have hlen := hx.trans (mem_words_length hg)
    have hm : x ∈ labels := by simpa only [labels,hlen] using mem_words_of_length x
    exact hpInv x hm
  rw [hs, transform_eq_walsh _ hg] at he
  have hb := bent_parity g hg
  change walsh parityPhase g = 128 ∨ walsh parityPhase g = -128 at hb
  simp [χ, sgn, hd] at he
  omega

/-- For every nontrivial character there is a test t in its negative
half with a mass-one spectral half (the |F(t)| = 2 condition).
This is the full hyperplane-spanning step, not yet the classification
of each mass-one half itself. -/
theorem diagonal_four_half_tests_span (f : Word → Int)
    (hf : f zeroWord = 4)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (a : Word) (ha : a ∈ labels) (ha0 : 0 < bits a) :
    ∃ t ∈ labels, χ a t = -1 ∧ (f t = 2 ∨ f t = -2) := by
  obtain ⟨t,ht,hs,he,hn⟩ := diagonal_four_even_in_each_side f hf hp hpar a ha ha0 true
  have hsign : χ a t = -1 := by simpa [sgn] using hs
  have ht0 : 0 < bits t := by
    by_cases h : bits t = 0
    · have hh := dot_of_zero_bits a t h
      simp [χ,hh,sgn] at hsign
    · omega
  have hb := pd_bound_at_diagonal f hp t ht
  have hneg := pd_bent_no_saturation f hp hpar t ht ht0 true
  have hpos := pd_bent_no_saturation f hp hpar t ht ht0 false
  have hpar' := hpar t ht
  rw [hf] at hb hneg hpos
  simp [sgn] at hneg hpos
  exact ⟨t,ht,hsign,by omega⟩

#print axioms pd_bent_no_saturation
#print axioms diagonal_four_half_tests_span


theorem xor_bits_zero_eq (a b : Word) (hl : a.length = b.length)
    (h : bits (xorWord a b) = 0) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at hl
    | cons b bs =>
      have hlen : as.length = bs.length := by simpa using hl
      change (xor a b).toNat + bits (xorWord as bs) = 0 at h
      have htail := ih bs hlen (by omega)
      have hab : a = b := by
        have hh : (xor a b).toNat = 0 := by omega
        cases a <;> cases b <;> simp_all
      rw [hab, htail]

private theorem S_const_zero (l : List α) : S l (fun _ => 0) = 0 := by
  simpa only [Int.zero_mul] using S_mul l (fun _ => 1) 0

private theorem singleton_sum (n : Nat) (x : Word) (k : Int) (hx : x ∈ words n) :
    S (words n) (fun a => if a = x then k else 0) = k := by
  induction n generalizing x with
  | zero =>
    have hh : x.length = 0 := mem_words_length hx
    cases x <;> simp_all [S, words]
  | succ n ih =>
    cases x with
    | nil => have hl := mem_words_length hx; simp at hl
    | cons u x =>
      have hl : x.length = n := by simpa using mem_words_length hx
      have hx' : x ∈ words n := by
        simpa only [hl] using mem_words_of_length x
      have hih := ih x hx'
      have split : S (words (n+1)) (fun a => if a = (u::x) then k else 0) =
          S (words n) (fun a => if (false::a) = (u::x) then k else 0) +
          S (words n) (fun a => if (true::a) = (u::x) then k else 0) := by
        unfold S
        rw [words, List.map_append, int_sum_append]
        simp only [List.map_map, Function.comp_def]
      rw [split]
      cases u
      · have hsame : (fun a : Word => if (false::a) = (false::x) then k else 0) =
              (fun a => if a = x then k else 0) := by funext a; simp
        have hdiff : (fun a : Word => if (true::a) = (false::x) then k else 0) =
              (fun _ => 0) := by funext a; simp
        rw [hsame, hdiff, hih, S_const_zero, Int.add_zero]
      · have hsame : (fun a : Word => if (true::a) = (true::x) then k else 0) =
              (fun a => if a = x then k else 0) := by funext a; simp
        have hdiff : (fun a : Word => if (false::a) = (true::x) then k else 0) =
              (fun _ => 0) := by funext a; simp
        rw [hsame, hdiff, hih, S_const_zero, Int.zero_add]

private theorem S_mod (l : List α) (f : α → Int) (k : Int) :
    S l f % k = S l (fun a => f a % k) % k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a + S l f) % k = (f a % k + S l (fun a => f a % k)) % k
    rw [Int.add_emod (f a) (S l f) k, ih]
    symm
    simpa only [Int.emod_emod] using
      (Int.add_emod (f a % k) (S l (fun a => f a % k)) k)

/-- A single remaining local obligation for quarter integrality:
the small (mass-one) side of each |F(t)|=2 split has only quarter
atoms. It is about the smaller side only, not the whole spectrum. -/
def MassOneHalvesQuarter (f : Word → Int) : Prop :=
  ∀ t ∈ labels, ∀ b : Bool, f t = sgn b * 2 →
    ∀ a ∈ labels, χ a t ≠ sgn b → walsh f a % 4096 = 0

theorem diagonal_four_quarter_of_halves (f : Word → Int)
    (hf : f zeroWord = 4)
    (hp : ∀ x ∈ labels, 0 ≤ walsh f x)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hhalf : MassOneHalvesQuarter f) :
    ∀ a ∈ labels, walsh f a % 4096 = 0 := by
  have unique (a b : Word) (ha : a ∈ labels) (hb : b ∈ labels)
      (hna : walsh f a % 4096 ≠ 0) (hnb : walsh f b % 4096 ≠ 0) : a = b := by
    by_cases hab : a = b
    · exact hab
    · have hne : 0 < bits (xorWord a b) := by
        by_cases hz : bits (xorWord a b) = 0
        · exact False.elim (hab (xor_bits_zero_eq a b ((mem_words_length ha).trans (mem_words_length hb).symm) hz))
        · omega
      obtain ⟨t,ht,hχ,hval⟩ := diagonal_four_half_tests_span f hf hp hpar
        (xorWord a b) (xor_mem ha hb) hne
      obtain ⟨s,hs⟩ : ∃ s : Bool, f t = sgn s * 2 := by
        rcases hval with h | h
        · exact ⟨false, by simpa [sgn] using h⟩
        · exact ⟨true, by simpa [sgn] using h⟩
      have hc (g : Word) (hg : g ∈ labels) (hr : walsh f g % 4096 ≠ 0) : χ g t = sgn s := by
        by_cases hg' : χ g t = sgn s
        · exact hg'
        · exact False.elim (hr (hhalf t ht s hs g hg hg'))
      rw [chi_xorWord t a b ((mem_words_length ha).trans (mem_words_length hb).symm),
        hc a ha hna, hc b hb hnb] at hχ
      cases s <;> simp [sgn] at hχ
  intro a ha
  by_cases hna : walsh f a % 4096 = 0
  · exact hna
  · have ht := total_raw_mass_diagonal f
    rw [hf] at ht
    have hS : S labels (fun b => walsh f b % 4096) =
        S labels (fun b => if b = a then walsh f a % 4096 else 0) := by
      apply S_congr
      intro b hb
      by_cases e : b = a
      · simp [e]
      · have h : walsh f b % 4096 = 0 := by
          by_cases h' : walsh f b % 4096 = 0
          · exact h'
          · exact False.elim (e (unique b a hb ha h' hna))
        simp [h,e]
    have h := S_mod labels (walsh f) 4096
    have hsingle : (S labels (fun b => if b = a then walsh f a % 4096 else 0)) =
        walsh f a % 4096 := singleton_sum 14 a _ ha
    rw [ht, hS, hsingle] at h
    omega

#print axioms diagonal_four_quarter_of_halves


/-- Unnormalized spectral masses on the side opposite the saturated
sign of the larger half. Every coefficient is an exact integer. -/
def smallHalf (f : Word → Int) (t : Word) (b : Bool) (a : Word) : Int :=
  if χ a t = sgn b then 0 else walsh f a

theorem smallHalf_nonnegative (f : Word → Int) (t : Word) (b : Bool)
    (hp : ∀ a ∈ labels, 0 ≤ walsh f a) :
    ∀ a ∈ labels, 0 ≤ smallHalf f t b a := by
  intro a ha
  unfold smallHalf
  split
  · decide
  · exact hp a ha

theorem smallHalf_transform (f : Word → Int) (t : Word) (ht : t ∈ labels)
    (b : Bool) (x : Word) (hx : x ∈ labels) :
    2 * walsh (smallHalf f t b) x = 16384 * (f x - sgn b * f (xorWord x t)) := by
  have H : 2 * walsh (smallHalf f t b) x =
      walsh (walsh f) x + (-sgn b) * walsh (walsh f) (xorWord x t) := by
    change 2 * S labels (fun a => smallHalf f t b a * χ x a) =
      S labels (fun a => walsh f a * χ x a) +
        (-sgn b) * S labels (fun a => walsh f a * χ (xorWord x t) a)
    rw [← S_mul labels _ (-sgn b), ← S_add, ← S_mul]
    apply S_congr
    intro a _
    rw [chi_xorWord a x t ((mem_words_length hx).trans (mem_words_length ht).symm),
      chi_symm t a]
    rcases chi_cases a t with h | h <;> cases b <;> simp [smallHalf, h, sgn, Int.mul_neg] <;> omega
  rw [H, walsh_involution f x hx, walsh_involution f _ (xor_mem hx ht)]
  cases b <;> simp [sgn, Int.mul_sub] <;> omega

theorem xor_zero_left (t : Word) (n : Nat) (hn : t.length = n) :
    xorWord (List.replicate n false) t = t := by
  subst n
  induction t with
  | nil => rfl
  | cons a t ih => simp [xorWord, List.replicate_succ, ih]

theorem smallHalf_mass (f : Word → Int) (t : Word) (ht : t ∈ labels) (b : Bool)
    (hf : f zeroWord = 4) (htwo : f t = sgn b * 2) :
    S labels (smallHalf f t b) = 16384 := by
  have H := smallHalf_transform f t ht b zeroWord zeroWord_mem
  have hz : xorWord zeroWord t = t := xor_zero_left t 14 (mem_words_length ht)
  rw [walsh_at_zero, hf, hz, htwo] at H
  cases b <;> simp [sgn] at H <;> omega

theorem smallHalf_moment_bounds (f : Word → Int) (t : Word) (ht : t ∈ labels) (b : Bool)
    (hp : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hf : f zeroWord = 4) (htwo : f t = sgn b * 2)
    (x : Word) (hx : x ∈ labels) :
    -2 ≤ f x - sgn b * f (xorWord x t) ∧ f x - sgn b * f (xorWord x t) ≤ 2 := by
  have hm := smallHalf_mass f t ht b hf htwo
  have hpos := smallHalf_nonnegative f t b hp
  have ht := smallHalf_transform f t ht b x hx
  have hhi : walsh (smallHalf f t b) x ≤ S labels (smallHalf f t b) := by
    apply S_le
    intro a ha
    rcases chi_cases x a with he | he <;> rw [he] <;> have h := hpos a ha <;> omega
  have hlo : -S labels (smallHalf f t b) ≤ walsh (smallHalf f t b) x := by
    rw [← Int.neg_one_mul, ← S_mul]
    apply S_le
    intro a ha
    rcases chi_cases x a with he | he <;> rw [he] <;> have h := hpos a ha <;> omega
  rw [hm] at hhi hlo
  omega

#print axioms smallHalf_moment_bounds


private def overlap : Word → Word → Nat
  | (a::x), (b::y) => (a && b).toNat + overlap x y
  | _, _ => 0

private theorem xor_weight_formula (x t : Word) (hl : x.length = t.length) :
    bits (xorWord x t) + 2 * overlap x t = bits x + bits t := by
  induction x generalizing t with
  | nil => cases t <;> simp_all [bits, xorWord, overlap]
  | cons a x ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have h := ih t (by simpa using hl)
      cases a <;> cases b <;> simp only [xorWord, overlap, Bool.false_and,
        Bool.true_and, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false,
        bits, Bool.toNat, Bool.cond_false, Bool.cond_true] <;> omega

private theorem overlap_dot (x t : Word) (hl : x.length = t.length) :
    (dot x t).toNat = overlap x t % 2 := by
  induction x generalizing t with
  | nil => cases t <;> simp_all [dot, overlap]
  | cons a x ih =>
    cases t with
    | nil => simp at hl
    | cons b t =>
      have h := ih t (by simpa using hl)
      cases a <;> cases b <;> cases he : dot x t <;>
        simp [dot, overlap, he, Bool.toNat] at h ⊢ <;> omega

private theorem qbit_mod (n : Nat) : qbit (n % 4) = qbit n := by
  simp [qbit, Nat.mod_mod]

private theorem qbit_polar_residues :
    ∀ a b c d : Fin 4,
      (a.val + 2*d.val) % 4 = (b.val+c.val) % 4 →
      qbit a.val =
        (qbit b.val + qbit c.val + ((d.val % 2 : Nat) : Int) +
          ((b.val % 2 : Nat) : Int)*((c.val % 2 : Nat) : Int)) % 2 := by
  decide

/-- The polar form in the fourteen free-bit coordinates is the
ordinary dot product plus the product of the two bit parities. -/
theorem parity_polar_formula (x t : Word) (hl : x.length = t.length) :
    w (xorWord x t) % 2 =
      (w x % 2 + w t % 2 + ((dot x t).toNat : Int) +
        ((bits x % 2 : Nat) : Int)*((bits t % 2 : Nat) : Int)) % 2 := by
  let a : Fin 4 := ⟨bits (xorWord x t) % 4, by omega⟩
  let b : Fin 4 := ⟨bits x % 4, by omega⟩
  let c : Fin 4 := ⟨bits t % 4, by omega⟩
  let d : Fin 4 := ⟨overlap x t % 4, by omega⟩
  have hw := xor_weight_formula x t hl
  have hm : (a.val + 2*d.val) % 4 = (b.val+c.val) % 4 := by
    dsimp [a,b,c,d]
    omega
  have h := qbit_polar_residues a b c d hm
  dsimp [a,b,c,d] at h
  rw [qbit_mod, qbit_mod, qbit_mod] at h
  have red (n : Int) : (n % 4) % 2 = n % 2 := by omega
  simp only [w_mod_eq_qbit, overlap_dot x t hl, Int.natCast_emod, red] at h ⊢
  exact h

#print axioms parity_polar_formula


def polarValue (x t : Word) : Int :=
  (((dot x t).toNat : Int) +
    ((bits x % 2 : Nat) : Int)*((bits t % 2 : Nat) : Int)) % 2

/-- After multiplication by two, the mass-one half has values 0 or
±2 on the polar hyperplane and ±1 off it. -/
theorem smallHalf_moment_cases (f : Word → Int) (t : Word) (ht : t ∈ labels) (b : Bool)
    (hp : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hf : f zeroWord = 4) (htwo : f t = sgn b * 2)
    (x : Word) (hx : x ∈ labels) :
    let m := f x - sgn b * f (xorWord x t)
    (polarValue x t = 0 → m = -2 ∨ m = 0 ∨ m = 2) ∧
      (polarValue x t = 1 → m = -1 ∨ m = 1) := by
  have hb := smallHalf_moment_bounds f t ht b hp hf htwo x hx
  have ht0 : w t % 2 = 0 := by
    have he := hpar t ht
    cases b <;> simp [sgn] at htwo <;> omega
  have hxpar := hpar x hx
  have hepar := hpar _ (xor_mem hx ht)
  have hpolar := parity_polar_formula x t ((mem_words_length hx).trans (mem_words_length ht).symm)
  rw [ht0] at hpolar
  simp only [Int.add_zero, Int.add_assoc] at hpolar
  have hcancel (a b : Int) : (a % 2 + (a % 2 + b) % 2) % 2 = b % 2 := by omega
  have hmod : (f x - sgn b * f (xorWord x t)) % 2 = polarValue x t := by
    calc
      _ = (f x % 2 + f (xorWord x t) % 2) % 2 := by
        cases b <;> simp [sgn] <;> omega
      _ = (w x % 2 + w (xorWord x t) % 2) % 2 := by rw [hxpar, hepar]
      _ = _ := by
        rw [hpolar]
        exact hcancel _ _
  dsimp only
  omega

#print axioms smallHalf_moment_cases


theorem walsh_translate (f : Word → Int) (t x : Word) (ht : t ∈ labels) (hx : x ∈ labels) :
    walsh (fun a => f (xorWord a t)) x = χ x t * walsh f x := by
  rw [← transform_eq_walsh _ hx, ← transform_eq_walsh _ hx]
  exact transform_translate x t ((mem_words_length hx).trans (mem_words_length ht).symm) f

theorem walsh_add (f g : Word → Int) (x : Word) (hx : x ∈ labels) :
    walsh (fun a => f a + g a) x = walsh f x + walsh g x := by
  simp only [← transform_eq_walsh _ hx]
  exact transform_add x f g

theorem walsh_sub (f g : Word → Int) (x : Word) (hx : x ∈ labels) :
    walsh (fun a => f a - g a) x = walsh f x - walsh g x := by
  simp only [← transform_eq_walsh _ hx]
  exact transform_sub x f g

private theorem S_walsh_selfadjoint (f g : Word → Int) :
    S labels (fun x => f x * walsh g x) = S labels (fun y => g y * walsh f y) := by
  change S labels (fun x => f x * S labels (fun y => g y * χ x y)) =
    S labels (fun y => g y * S labels (fun x => f x * χ y x))
  calc
    _ = S labels (fun x => S labels (fun y => f x * (g y * χ x y))) := by
      apply S_congr
      intro x _
      exact (S_mul _ _ _).symm
    _ = S labels (fun y => S labels (fun x => f x * (g y * χ x y))) :=
      S_swap _ _ _
    _ = _ := by
      apply S_congr
      intro y _
      rw [← S_mul]
      apply S_congr
      intro x _
      rw [chi_symm x y]
      ac_rfl

/-- Raw Walsh Parseval, with all powers of two carried as exact integers. -/
theorem raw_parseval (f : Word → Int) :
    S labels (fun x => walsh f x * walsh f x) = 16384 * S labels (fun x => f x * f x) := by
  have h := S_walsh_selfadjoint (walsh f) f
  rw [h, ← S_mul]
  apply S_congr
  intro x hx
  rw [walsh_involution f x hx]
  ac_rfl

private theorem dot_full_ones (x : Word) :
    (dot x (List.replicate x.length true)).toNat = bits x % 2 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> cases hd : dot x (List.replicate x.length true) <;>
      simp [dot, bits, List.replicate_succ, hd, Bool.toNat] at ih ⊢ <;> omega

private theorem bits_full_ones (n : Nat) : bits (List.replicate n true) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bits, List.replicate_succ, ih]; omega

def polarFrequency (t : Word) : Word :=
  if bits t % 2 = 0 then t else xorWord t (List.replicate t.length true)

theorem polarFrequency_mem (t : Word) (ht : t ∈ labels) : polarFrequency t ∈ labels := by
  unfold polarFrequency
  split
  · exact ht
  · apply xor_mem ht
    have h : (List.replicate t.length true).length = 14 := by simp [mem_words_length ht]
    simpa only [labels,h] using mem_words_of_length (List.replicate t.length true)

theorem polarFrequency_nonzero (t : Word) (ht : t ∈ labels) (ht0 : 0 < bits t) :
    0 < bits (polarFrequency t) := by
  have ht' := mem_words_length ht
  unfold polarFrequency
  split
  · exact ht0
  · rename_i hz
    have hl : t.length = (List.replicate t.length true).length := by simp
    by_cases h : bits (xorWord t (List.replicate t.length true)) = 0
    · have he := xor_bits_zero_eq t _ hl h
      have hw := congrArg bits he
      rw [bits_full_ones, ht'] at hw
      omega
    · omega

theorem polarFrequency_sign (x t : Word) (hl : x.length = t.length) :
    χ (polarFrequency t) x = 1 - 2 * polarValue x t := by
  unfold polarFrequency polarValue
  split
  · rename_i he
    rw [chi_symm t x, he]
    cases hd : dot x t <;> simp [χ, sgn, hd, Bool.toNat]
  · rename_i he
    have ht : bits t % 2 = 1 := by omega
    have hd : (dot x (List.replicate t.length true)).toNat = bits x % 2 := by
      rw [← hl]
      exact dot_full_ones x
    rw [chi_xorWord x t _ (by simp), chi_symm t x, chi_symm (List.replicate t.length true) x]
    rw [ht]
    cases hx : dot x t <;> cases hy : dot x (List.replicate t.length true) <;>
      simp [χ,sgn,hx,hy,← hd, Bool.toNat]

#print axioms raw_parseval
#print axioms polarFrequency_sign


theorem walsh_translate_add (v : Word → Int) (u x : Word) (hu : u ∈ labels) (hx : x ∈ labels) :
    walsh (fun a => v a + v (xorWord a u)) x = (1 + χ x u) * walsh v x := by
  rw [walsh_add _ _ _ hx, walsh_translate _ _ _ hu hx, Int.add_mul, Int.one_mul]

theorem walsh_translate_sub (v : Word → Int) (u x : Word) (hu : u ∈ labels) (hx : x ∈ labels) :
    walsh (fun a => v a - v (xorWord a u)) x = (1 - χ x u) * walsh v x := by
  rw [walsh_sub _ _ _ hx, walsh_translate _ _ _ hu hx, Int.sub_mul, Int.one_mul]

private theorem negative_character_count (u : Word) (hu : u ∈ labels) (hu0 : 0 < bits u) :
    S labels (fun x => if χ u x = -1 then 1 else 0) = 8192 := by
  have H : 2 * S labels (fun x => if χ u x = -1 then 1 else 0) =
      S labels (fun x => (1 : Int) + -χ u x) := by
    rw [← S_mul]
    apply S_congr
    intro x _
    rcases chi_cases u x with h | h <;> rw [h] <;> decide
  have hneg := S_mul labels (χ u) (-1)
  simp only [Int.neg_one_mul, nontrivial_character_sum u hu hu0, Int.mul_zero] at hneg
  rw [S_add, sum_ones, hneg] at H
  have he : labels.length = 16384 := by rw [labels, words_count]
  rw [he] at H
  omega

/-- Pairing frequencies across the polar character gives constant
nonzero pair sums and an exact antisymmetric Parseval energy.
Here the energy counts both entries of each pair. -/
theorem smallHalf_pair_shape (f : Word → Int) (t : Word) (ht : t ∈ labels) (b : Bool)
    (hp : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hf : f zeroWord = 4) (htwo : f t = sgn b * 2) :
    let v := smallHalf f t b
    let u := polarFrequency t
    let P := fun a => v a + v (xorWord a u)
    let D := fun a => v a - v (xorWord a u)
    (∃ c : Int, 0 < c ∧ ∀ a ∈ labels, P a = 0 ∨ P a = c) ∧
      S labels (fun a => D a * D a) = 134217728 := by
  dsimp only
  let v := smallHalf f t b
  let u := polarFrequency t
  let P := fun a => v a + v (xorWord a u)
  let D := fun a => v a - v (xorWord a u)
  have hu : u ∈ labels := polarFrequency_mem t ht
  have ht0 : 0 < bits t := by
    by_cases hz : bits t = 0
    · have hzero : t = zeroWord := by
        have hlength : t.length = zeroWord.length :=
          (mem_words_length ht).trans (mem_words_length zeroWord_mem).symm
        have hzxor : xorWord zeroWord t = t := xor_zero_left t 14 (mem_words_length ht)
        exact (xor_bits_zero_eq zeroWord t hlength.symm (by rwa [hzxor])).symm
      rw [hzero, hf] at htwo
      cases b <;> simp [sgn] at htwo
    · omega
  have hu0 : 0 < bits u := polarFrequency_nonzero t ht ht0
  have hP : ∀ a ∈ labels, 0 ≤ P a := by
    intro a ha
    exact Int.add_nonneg (smallHalf_nonnegative f t b hp a ha)
      (smallHalf_nonnegative f t b hp _ (xor_mem ha hu))
  have hPmass : walsh P zeroWord = 32768 := by
    change walsh (fun a => v a + v (xorWord a u)) zeroWord = _
    rw [walsh_translate_add v u _ hu zeroWord_mem, chi_zeroWord, walsh_at_zero]
    change (1+1) * S labels (smallHalf f t b) = _
    rw [smallHalf_mass f t ht b hf htwo]
    decide
  have hPv (x : Word) (hx : x ∈ labels) :
      walsh P x = 0 ∨ walsh P x = 32768 ∨ walsh P x = -32768 := by
    have hc : χ x u = 1 - 2 * polarValue x t := by
      rw [chi_symm x u]
      exact polarFrequency_sign x t ((mem_words_length hx).trans (mem_words_length ht).symm)
    have hm := smallHalf_moment_cases f t ht b hp hpar hf htwo x hx
    have hW := smallHalf_transform f t ht b x hx
    have hr : polarValue x t = 0 ∨ polarValue x t = 1 := by unfold polarValue; omega
    change walsh (fun a => v a + v (xorWord a u)) x = 0 ∨ _ ∨ _
    have h := walsh_translate_add v u x hu hx
    change walsh P x = (1 + χ x u) * walsh v x at h
    rcases hr with hr | hr
    · rw [hc, hr] at h
      have he := hm.1 hr
      change 2 * walsh v x = _ at hW
      change walsh P x = 0 ∨ walsh P x = 32768 ∨ walsh P x = -32768
      omega
    · rw [hc, hr] at h
      change walsh P x = 0 ∨ walsh P x = 32768 ∨ walsh P x = -32768
      simp at h
      exact Or.inl h
  have hDp (x : Word) (hx : x ∈ labels) :
      walsh D x * walsh D x = if χ u x = -1 then 268435456 else 0 := by
    have hc : χ u x = 1 - 2 * polarValue x t :=
      polarFrequency_sign x t ((mem_words_length hx).trans (mem_words_length ht).symm)
    have hr : polarValue x t = 0 ∨ polarValue x t = 1 := by unfold polarValue; omega
    have hm := smallHalf_moment_cases f t ht b hp hpar hf htwo x hx
    have hW := smallHalf_transform f t ht b x hx
    have h := walsh_translate_sub v u x hu hx
    change walsh D x = (1 - χ x u) * walsh v x at h
    change 2 * walsh v x = _ at hW
    rw [chi_symm x u, hc] at h
    rw [hc]
    rcases hr with hr | hr
    · rw [hr] at h ⊢
      have hzero : walsh D x = 0 := by simpa using h
      rw [hzero]
      decide
    · rw [hr] at h ⊢
      have he := hm.2 hr
      have he' : walsh D x = 16384 ∨ walsh D x = -16384 := by omega
      rcases he' with he' | he' <;> rw [he'] <;> decide
  have hinvP (x : Word) (hx : x ∈ labels) : walsh (walsh P) x = 16384 * P x :=
    walsh_involution P x hx
  have hposP : ∀ x ∈ labels, 0 ≤ walsh (walsh P) x := by
    intro x hx
    rw [hinvP x hx]
    have hh := hP x hx
    omega
  let c := 2 * S labels (fun x => if walsh P x = 0 then 0 else 1)
  have hcprod (a : Word) (ha : a ∈ labels) (hpa : 0 < P a) (x : Word) (hx : x ∈ labels) :
      walsh P x * χ a x = 32768 * (if walsh P x = 0 then 0 else 1) := by
    have hpos : 0 < walsh (walsh P) a := by rw [hinvP a ha]; omega
    rcases hPv x hx with hz | hz | hz
    · simp [hz]
    · have hh : walsh P x = sgn false * walsh P zeroWord := by rw [hz,hPmass]; decide
      have hs := saturation_on_support (walsh P) hposP x hx false hh a ha hpos
      rw [← chi_symm x a, hs, hz]; decide
    · have hh : walsh P x = sgn true * walsh P zeroWord := by rw [hz,hPmass]; decide
      have hs := saturation_on_support (walsh P) hposP x hx true hh a ha hpos
      rw [← chi_symm x a, hs, hz]; decide
  have hcpos : 0 < c := by
    have hn (x : Word) (_hx : x ∈ labels) : 0 ≤ (if walsh P x = 0 then (0 : Int) else 1) := by
      split <;> decide
    have hz : S labels (fun x => if walsh P x = 0 then (0 : Int) else 1) ≠ 0 := by
      intro hS
      have h := S_zero_of_pointwise_nonneg labels _ hn hS zeroWord zeroWord_mem
      simp [hPmass] at h
    have hnon := S_le labels (fun _ => 0) _ hn
    rw [S_const_zero] at hnon
    dsimp [c]
    omega
  have hcA (a : Word) (ha : a ∈ labels) : P a = 0 ∨ P a = c := by
    by_cases hz : P a = 0
    · exact Or.inl hz
    · right
      have hh : walsh (walsh P) a = 32768 * S labels (fun x => if walsh P x = 0 then 0 else 1) := by
        rw [← S_mul]
        apply S_congr
        intro x hx
        exact hcprod a ha (by have h := hP a ha; omega) x hx
      rw [hinvP a ha] at hh
      dsimp [c]
      omega
  constructor
  · exact ⟨c,hcpos,hcA⟩
  · have h := raw_parseval D
    have hs : S labels (fun x => walsh D x * walsh D x) =
        268435456 * S labels (fun x => if χ u x = -1 then 1 else 0) := by
      rw [← S_mul]
      apply S_congr
      intro x hx
      rw [hDp x hx]
      split <;> decide
    rw [hs, negative_character_count u hu hu0] at h
    change S labels (fun a => D a * D a) = _
    omega

#print axioms smallHalf_pair_shape

end Zaremsky.Fourier

namespace Zaremsky.Fourier

theorem walsh_spike (x : Word) (hx : x ∈ labels) (k : Int) (a : Word) :
    walsh (fun y => if y = x then k else 0) a = k * χ a x := by
  change S labels (fun y => (if y = x then k else 0) * χ a y) = _
  rw [← singleton_sum 14 x (k * χ a x) hx]
  apply S_congr
  intro y _
  by_cases h : y = x <;> simp [h]

end Zaremsky.Fourier

namespace Zaremsky.Fourier

theorem bent_no_period (t : Word) (ht : t ∈ labels) (ht0 : 0 < bits t) :
    ¬ ∀ x ∈ labels, parityPhase (xorWord x t) = parityPhase x := by
  intro hpInv
  obtain ⟨g,hl,hd⟩ := exists_negative_character t ht0
  have hg : g ∈ labels := by
    simpa only [labels, hl.trans (mem_words_length ht)] using mem_words_of_length g
  have he := transform_translate g t hl parityPhase
  have hs : transform g (fun x => parityPhase (xorWord x t)) = transform g parityPhase := by
    apply transform_ext
    intro x hx
    have hlen := hx.trans (mem_words_length hg)
    have hm : x ∈ labels := by simpa only [labels,hlen] using mem_words_of_length x
    exact hpInv x hm
  rw [hs, transform_eq_walsh _ hg] at he
  have hb := bent_parity g hg
  change walsh parityPhase g = 128 ∨ walsh parityPhase g = -128 at hb
  simp [χ,sgn,hd] at he
  omega

end Zaremsky.Fourier

namespace Zaremsky.Fourier

/-- A triangular representation of a Boolean polynomial of degree at most two.
Each new bit contributes itself times an affine function of the later bits. -/
inductive Quad : Nat → Type
  | constant (b : Int) : Quad 0
  | step {n : Nat} (tail : Quad n) (b : Int) (cs : List Int) (hcs : cs.length = n) : Quad (n+1)

def Quad.eval : Quad n → Word → Int
  | .constant b, _ => b
  | .step q b cs _, a :: x => q.eval x + (if a then b + bitLinear cs x else 0)
  | .step q _ _ _, [] => q.eval []

theorem quadratic_of_order_three (n : Nat) (f : Word → Int)
    (hd : ∀ p : Plan, p.length = n → diffCount p = 3 → difference p f % 2 = 0) :
    ∃ q : Quad n, ∀ x : Word, x.length = n → f x % 2 = q.eval x % 2 := by
  induction n generalizing f with
  | zero =>
    refine ⟨.constant (f []), ?_⟩
    intro x hx
    cases x <;> simp_all [Quad.eval]
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih (fun x => f (false :: x)) (fun p hp hc => by
      exact hd (some false :: p) (by simp [hp]) hc)
    let δ : Word → Int := fun x => f (true :: x) - f (false :: x)
    obtain ⟨b,cs,hcs,he⟩ := affine_of_order_two n δ (fun p hp hc => by
      exact hd (none :: p) (by simp [hp]) (by simp [diffCount,hc]))
    refine ⟨.step q b cs hcs,?_⟩
    intro x hx
    cases x with
    | nil => simp at hx
    | cons v x =>
      simp only [List.length_cons, Nat.succ.injEq] at hx
      have h0 := hq x hx
      have ht := he x hx
      change (f (true :: x) - f (false :: x)) % 2 = (b + bitLinear cs x) % 2 at ht
      cases v <;> simp [Quad.eval] <;> omega

/-- The first unresolved normalized denominator has a quadratic odd mask. -/
theorem denominator11_quadratic_mask (f spectrum : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hscale : ∀ x ∈ labels, walsh f x = 8 * spectrum x) :
    ∃ q : Quad 14, ∀ g ∈ labels, spectrum g % 2 = q.eval g % 2 := by
  have hd : ∀ p : Plan, p.length = 14 → diffCount p = 3 → difference p spectrum % 2 = 0 := by
    intro p hp hc
    have he := plan_length p
    apply denominator_mask p hp (by omega) f spectrum hpar
    intro x hx
    rw [hc]
    exact hscale x hx
  obtain ⟨q,hq⟩ := quadratic_of_order_three 14 spectrum hd
  exact ⟨q,fun g hg => hq g (mem_words_length hg)⟩

#print axioms denominator11_quadratic_mask

end Zaremsky.Fourier
