import Std

/-!
# Zaremsky counterexample: checked finite reduction
Tested with Lean 4.19.0, using only Lean's standard library.

This file does NOT prove the finite Fourier rigidity lemma or Smith's theorem.
The conditional theorems take rigidity as an explicit parameter, not an axiom.
Distances in the finite orbit model are represented doubled and integer-valued.
-/

namespace Zaremsky

abbrev Word := List Bool

def words : Nat → List Word
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def labels : List Word := words 14

def bits : Word → Nat
  | [] => 0
  | b :: x => b.toNat + bits x

def fullWeight (x : Word) : Nat := bits x + bits x % 2

def w (x : Word) : Int := 6 - (fullWeight x : Int) / 2

def dot : Word → Word → Bool
  | a :: x, b :: y => xor (a && b) (dot x y)
  | _, _ => false

def sgn (b : Bool) : Int := if b then -1 else 1

def χ (g x : Word) : Int := sgn (dot g x)

def walsh (f : Word → Int) (g : Word) : Int :=
  (labels.map (fun x => f x * χ g x)).sum

def FourierRigidity : Prop :=
  ∀ f : Word → Int,
    (∀ x ∈ labels, bits x = 0 → f x = 6) →
    (∀ x ∈ labels, f x % 2 = w x % 2) →
    (∀ x ∈ labels, -max (w x) (-w x) ≤ f x ∧ f x ≤ max (w x) (-w x)) →
    (∀ g ∈ labels, 0 ≤ walsh f g) →
    ∀ x ∈ labels, 0 < w x → f x = w x ∨ f x = -w x

private def wt (b : Nat) : Int := 6 - ((b + b % 2 : Nat) : Int) / 2

def intervalAt (b : Nat) : Bool := decide (0 < b ∧ 0 < wt b)
def negativeAt (b : Nat) : Bool := decide (wt b < 0)
def interval (x : Word) : Bool := intervalAt (bits x)
def negative (x : Word) : Bool := negativeAt (bits x)
theorem interval_spec (x : Word) : interval x = true ↔ 0 < bits x ∧ 0 < w x := by
  simp [interval, intervalAt, w, wt, fullWeight]
theorem negative_spec (x : Word) : negative x = true ↔ w x < 0 := by
  unfold negative negativeAt w; exact decide_eq_true_iff

def n₀ : Nat := (labels.filter interval).length + 2 * (labels.filter negative).length
def r₀ : Int := (labels.map w).sum / 2 + 2 * (labels.filter negative).length

/-- Pascal's triangle, used to make closed census checks small enough for kernel reduction. -/
private def mergeCounts : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: mergeCounts as bs

private def histogram : Nat → List Int
  | 0 => [1]
  | n+1 => mergeCounts (histogram n) (0 :: histogram n)

private def weighted : List Int → (Nat → Int) → Int
  | [], _ => 0
  | c :: cs, f => c * f 0 + weighted cs (fun i => f (i+1))

private theorem weighted_merge (a b : List Int) (f : Nat → Int) :
    weighted (mergeCounts a b) f = weighted a f + weighted b f := by
  induction a generalizing b f with
  | nil => simp [mergeCounts, weighted]
  | cons a as ih =>
    cases b with
    | nil => simp [mergeCounts, weighted]
    | cons b bs =>
      simp only [mergeCounts, weighted, ih, Int.add_mul]
      omega

private theorem list_int_sum_append (a b : List Int) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem histogram_correct (n : Nat) (f : Nat → Int) :
    ((words n).map (fun x => f (bits x))).sum = weighted (histogram n) f := by
  induction n generalizing f with
  | zero => simp [words, bits, histogram, weighted]
  | succ n ih =>
    simp only [words, List.map_append, list_int_sum_append, List.map_map, Function.comp_def]
    have hf (x : Word) : bits (false :: x) = bits x := by simp [bits, Bool.toNat]
    have ht (x : Word) : bits (true :: x) = bits x + 1 := by
      change 1 + bits x = bits x + 1
      omega
    simp only [hf, ht, ih f, ih (fun i => f (i+1)), histogram, weighted_merge, weighted, Int.zero_mul, Int.zero_add]

private theorem filter_count (l : List α) (p : α → Bool) :
    ((l.filter p).length : Int) = (l.map (fun x => if p x then (1 : Int) else 0)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> simp [hp, ih, Int.add_comm]


private theorem interval_count : (labels.filter interval).length = 15913 := by
  have h : ((labels.filter interval).length : Int) = 15913 := by
    rw [filter_count]
    change ((words 14).map (fun x => if intervalAt (bits x) then (1 : Int) else 0)).sum = 15913
    rw [histogram_correct 14 (fun b => if intervalAt b then (1 : Int) else 0)]
    decide
  omega

private theorem negative_count : (labels.filter negative).length = 15 := by
  have h : ((labels.filter negative).length : Int) = 15 := by
    rw [filter_count]
    change ((words 14).map (fun x => if negativeAt (bits x) then (1 : Int) else 0)).sum = 15
    rw [histogram_correct 14 (fun b => if negativeAt b then (1 : Int) else 0)]
    decide
  omega

private theorem weight_total : (labels.map w).sum = 36864 := by
  change ((words 14).map (fun x => wt (bits x))).sum = _
  rw [histogram_correct]
  decide

theorem box_constants :
    (labels.filter interval).length = 15913 ∧
    (labels.filter negative).length = 15 ∧
    (labels.map w).sum = 36864 ∧ n₀ = 15943 ∧ r₀ = 18462 := by
  refine ⟨interval_count, negative_count, weight_total, ?_, ?_⟩
  · unfold n₀
    rw [interval_count, negative_count]
  · unfold r₀
    rw [weight_total, negative_count]
    decide

def contributionCap (x : Word) : Int :=
  if bits x = 0 then 6 else if 0 < w x then w x else if w x < 0 then 3 else 0

theorem cap_sum : (labels.map contributionCap).sum = 2 * r₀ := by
  rw [box_constants.2.2.2.2]
  change ((words 14).map (fun x => if bits x = 0 then 6 else if 0 < wt (bits x) then wt (bits x)
    else if wt (bits x) < 0 then 3 else 0)).sum = _
  rw [histogram_correct 14 (fun b => if b = 0 then 6 else if 0 < wt b then wt b else if wt b < 0 then 3 else 0)]
  decide

theorem mem_words_length {n : Nat} {x : Word} (h : x ∈ words n) :
    x.length = n := by
  induction n generalizing x with
  | zero => simpa [words] using h
  | succ n ih =>
    simp only [words, List.mem_append, List.mem_map] at h
    rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      simp [ih hy]

theorem mem_words_of_length (x : Word) : x ∈ words x.length := by
  induction x with
  | nil => simp [words]
  | cons b xs ih =>
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨xs, ih, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨xs, ih, rfl⟩)

theorem bits_le_length (x : Word) : bits x ≤ x.length := by
  induction x with
  | nil => simp [bits]
  | cons b x ih => cases b <;> simp [bits, Bool.toNat] <;> omega

theorem weight_bounds {x : Word} (h : x ∈ labels) : -1 ≤ w x ∧ w x ≤ 6 := by
  have hl : x.length = 14 := mem_words_length h
  have hb := bits_le_length x
  unfold w fullWeight
  omega

theorem zero_bits_weight {x : Word} (h : bits x = 0) : w x = 6 := by
  simp [w, fullWeight, h]

theorem chi_cases (g x : Word) : χ g x = 1 ∨ χ g x = -1 := by
  unfold χ sgn
  split <;> simp

def Δ (a b : Int) : Int := max (a - b) (b - a)

def reflect (yes : Bool) (W a : Int) : Int := if yes then W-a else a

def clamp (lo hi a : Int) : Int := max lo (min hi a)

theorem clamp_nonexpanding (lo hi a b : Int) :
    Δ (clamp lo hi a) (clamp lo hi b) ≤ Δ a b := by
  unfold Δ clamp
  omega

theorem clamp_retract {lo hi a : Int} (ha : lo ≤ a) (hb : a ≤ hi) :
    clamp lo hi a = a := by
  unfold clamp
  omega

theorem Δ_middle (W : Int) (yes : Bool) :
    Δ (W / 2) (reflect yes W (W / 2)) ≤ 1 := by
  cases yes <;> simp [reflect, Δ] <;> omega

structure BoxPoint where
  pos : Word → Int
  tag : Word → Bool
  bounded : ∀ x ∈ labels, interval x = true → 0 ≤ pos x ∧ pos x ≤ w x

def origin : BoxPoint where
  pos := fun _ => 0
  tag := fun _ => false
  bounded := by
    intro x _ hx
    simp [interval_spec] at hx
    omega

def midpoint : BoxPoint where
  pos := fun x => w x / 2
  tag := fun _ => false
  bounded := by
    intro x _ hx
    simp [interval_spec] at hx
    omega

def corner (p : BoxPoint) : Prop :=
  ∀ x ∈ labels, interval x = true → p.pos x = 0 ∨ p.pos x = w x

def profile (p : BoxPoint) (x : Word) : Int :=
  if bits x = 0 then 6
  else if 0 < w x then w x - 2 * p.pos x
  else if w x < 0 then -sgn (p.tag x) else 0

/-- Twice the maximum square distance for the two parity tags.
The independent simultaneous flips attain this bound, as proved below. -/
def square₂ (a b : Bool) : Int := if a = b then 4 else 2

def bitDist (a b : Bool) : Int := if a = b then 0 else 1

theorem square_bound (a b u v : Bool) :
    2 * (bitDist a u + bitDist (xor a b) (xor u v)) ≤ square₂ b v := by
  cases a <;> cases b <;> cases u <;> cases v <;>
    decide

theorem square_attains (a b v : Bool) :
    ∃ u : Bool, 2 * (bitDist a u + bitDist (xor a b) (xor u v)) = square₂ b v := by
  cases a <;> cases b <;> cases v <;> decide

/-- Contribution to the doubled orbit distance after one relative character move. -/
def cost₂ (p q : BoxPoint) (g x : Word) : Int :=
  if interval x then 2 * Δ (p.pos x) (reflect (dot g x) (w x) (q.pos x))
  else if negative x then square₂ (p.tag x) (xor (q.tag x) (dot g x))
  else 0

def distance₂ (p q : BoxPoint) (g : Word) : Int :=
  (labels.map (cost₂ p q g)).sum

def compatible (p q : BoxPoint) : Prop :=
  ∀ g ∈ labels, distance₂ p q g ≤ 2 * r₀

def admissible (p : BoxPoint) : Prop := compatible p p

private theorem sum_sub (l : List α) (a b : α → Int) :
    (l.map (fun x => a x - b x)).sum = (l.map a).sum - (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_le (l : List α) (a b : α → Int)
    (h : ∀ x ∈ l, a x ≤ b x) : (l.map a).sum ≤ (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

theorem dot_of_zero_bits (g x : Word) (hz : bits x = 0) : dot g x = false := by
  induction x generalizing g with
  | nil => cases g <;> rfl
  | cons b xs ih =>
    cases b
    · have hxs : bits xs = 0 := by simpa [bits, Bool.toNat] using hz
      cases g with
      | nil => rfl
      | cons c gs => cases c <;> simp [dot, ih gs hxs]
    · simp [bits, Bool.toNat] at hz

theorem local_distance_identity (p : BoxPoint) (g x : Word) (hx : x ∈ labels) :
    cost₂ origin p g x = contributionCap x - profile p x * χ g x := by
  by_cases hz : bits x = 0
  · have hw := zero_bits_weight hz
    have hs := dot_of_zero_bits g x hz
    simp [cost₂, contributionCap, profile, interval_spec, negative_spec, χ, sgn, hz, hw, hs]
  · by_cases hp : 0 < w x
    · have hi : interval x = true := by simp [interval_spec, hp]; omega
      have hb := p.bounded x hx hi
      cases hg : dot g x <;>
        simp [cost₂, contributionCap, profile, hi, hp, hz, hg, reflect, Δ, χ, sgn, origin] <;>
        omega
    · by_cases hn : w x < 0
      · cases hg : dot g x <;> cases ht : p.tag x <;>
          simp [cost₂, contributionCap, profile, interval_spec, negative_spec, hp, hn, hz, hg, ht,
            square₂, χ, sgn, origin]
      · simp [cost₂, contributionCap, profile, interval_spec, negative_spec, hp, hn, hz]

theorem distance_identity (p : BoxPoint) (g : Word) :
    distance₂ origin p g = 2 * r₀ - walsh (profile p) g := by
  unfold distance₂ walsh
  have hm : labels.map (cost₂ origin p g) =
      labels.map (fun x => contributionCap x - profile p x * χ g x) := by
    apply List.map_congr_left
    intro x hx
    simpa using local_distance_identity p g x hx
  rw [hm, sum_sub, cap_sum]

theorem compatible_iff_walsh_nonnegative (p : BoxPoint) :
    compatible origin p ↔ ∀ g ∈ labels, 0 ≤ walsh (profile p) g := by
  unfold compatible
  constructor <;> intro h g hg <;> specialize h g hg
  · rw [distance_identity] at h
    omega
  · rw [distance_identity]
    omega

theorem near_origin_is_corner (rigid : FourierRigidity) (p : BoxPoint)
    (h : compatible origin p) : corner p := by
  have hb := rigid (profile p)
  have h0 : ∀ x ∈ labels, bits x = 0 → profile p x = 6 := by
    intro x _ hx
    simp [profile, hx]
  have hpar : ∀ x ∈ labels, profile p x % 2 = w x % 2 := by
    intro x hx
    have hm := weight_bounds hx
    by_cases hz : bits x = 0
    · simp [profile, hz, zero_bits_weight hz]
    · by_cases hp : 0 < w x
      · simp [profile, hz, hp]
      · by_cases hn : w x < 0
        · cases ht : p.tag x <;> simp [profile, hz, hp, hn, ht, sgn] <;> omega
        · simp [profile, hz, hp, hn]
          omega
  have hcap : ∀ x ∈ labels, -max (w x) (-w x) ≤ profile p x ∧
      profile p x ≤ max (w x) (-w x) := by
    intro x hx
    have hm := weight_bounds hx
    by_cases hz : bits x = 0
    · simp [profile, hz, zero_bits_weight hz]; omega
    · by_cases hp : 0 < w x
      · have hi : interval x = true := by simp [interval_spec, hp]; omega
        have hu := p.bounded x hx hi
        simp [profile, hz, hp]
        omega
      · by_cases hn : w x < 0
        · cases ht : p.tag x <;> simp [profile, hz, hp, hn, ht, sgn] <;> omega
        · simp [profile, hz, hp, hn]
          omega
  intro x hx hi
  have hw := (show 0 < bits x ∧ 0 < w x by simpa [interval_spec] using hi)
  have hz : bits x ≠ 0 := by omega
  have he := hb h0 hpar hcap ((compatible_iff_walsh_nonnegative p).mp h) x hx hw.2
  simp [profile, hz, hw.2] at he
  omega

private theorem sum_add (l : List α) (a b : α → Int) :
    (l.map (fun x => a x + b x)).sum = (l.map a).sum + (l.map b).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_mul (l : List α) (a : α → Int) (k : Int) :
    (l.map (fun x => k * a x)).sum = k * (l.map a).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

private theorem sum_neg (l : List α) (a : α → Int) :
    (l.map (fun x => -a x)).sum = -(l.map a).sum := by
  simpa using sum_mul l a (-1)

def bias (x : Word) : Int := (x.map sgn).sum

def paritySign (x : Word) : Int := if bits x % 2 = 0 then 1 else -1

private theorem bias_formula (x : Word) : bias x = (x.length : Int) - 2 * bits x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change sgn b + bias x = ((x.length + 1 : Nat) : Int) - 2 * ((b.toNat + bits x : Nat) : Int)
    rw [ih]
    cases b <;> simp [sgn, Bool.toNat] <;> omega

private theorem paritySign_false (x : Word) : paritySign (false :: x) = paritySign x := by
  simp [paritySign, bits, Bool.toNat]

private theorem paritySign_true (x : Word) : paritySign (true :: x) = -paritySign x := by
  change (if (1 + bits x) % 2 = 0 then (1 : Int) else -1) =
    -(if bits x % 2 = 0 then (1 : Int) else -1)
  split <;> split <;> omega

private theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> decide

private theorem chi_false (a : Bool) (g x : Word) : χ (a :: g) (false :: x) = χ g x := by
  simp [χ, dot]

private theorem chi_true (a : Bool) (g x : Word) : χ (a :: g) (true :: x) = sgn a * χ g x := by
  simp [χ, dot, sgn_xor]

def tsum (n : Nat) (g : Word) (f : Word → Int) : Int :=
  ((words n).map (fun x => f x * χ g x)).sum

private theorem int_sum_append (a b : List Int) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem tsum_step (n : Nat) (a : Bool) (g : Word) (f : Word → Int) :
    tsum (n+1) (a :: g) f =
      tsum n g (fun x => f (false :: x)) +
        sgn a * tsum n g (fun x => f (true :: x)) := by
  simp only [tsum, words, List.map_append, int_sum_append, List.map_map,
    Function.comp_def, chi_false, chi_true]
  rw [← sum_mul]
  apply congrArg (fun a => ((words n).map (fun x => f (false :: x) * χ g x)).sum + a)
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Int.mul_left_comm]

private theorem tsum_add' (n : Nat) (g : Word) (f h : Word → Int) :
    tsum n g (fun x => f x + h x) = tsum n g f + tsum n g h := by
  simpa only [tsum, Int.add_mul] using
    sum_add (words n) (fun x => f x * χ g x) (fun x => h x * χ g x)

private theorem tsum_neg' (n : Nat) (g : Word) (f : Word → Int) :
    tsum n g (fun x => -f x) = -tsum n g f := by
  simpa only [tsum, Int.neg_mul] using sum_neg (words n) (fun x => f x * χ g x)

private theorem tsum_const_mul (n : Nat) (g : Word) (f : Word → Int) (k : Int) :
    tsum n g (fun x => k * f x) = k * tsum n g f := by
  simpa only [tsum, Int.mul_assoc] using sum_mul (words n) (fun x => f x * χ g x) k

private theorem transforms_nonnegative (n : Nat) (g : Word) (hg : g.length = n) :
    0 ≤ tsum n g (fun _ => 1) ∧
    0 ≤ tsum n g bias ∧ 0 ≤ tsum n g paritySign := by
  induction n generalizing g with
  | zero =>
    cases g with
    | nil => decide
    | cons a g => simp at hg
  | succ n ih =>
    cases g with
    | nil => simp at hg
    | cons a g =>
      simp only [List.length_cons, Nat.succ.injEq] at hg
      obtain ⟨hc, hb, hp⟩ := ih g hg
      rw [tsum_step, tsum_step n a g bias, tsum_step n a g paritySign]
      simp only [paritySign_false, paritySign_true, tsum_neg']
      change 0 ≤ tsum n g (fun _ => 1) + sgn a * tsum n g (fun _ => 1) ∧
        0 ≤ tsum n g (fun x => 1 + bias x) + sgn a * tsum n g (fun x => -1 + bias x) ∧
        0 ≤ tsum n g paritySign + sgn a * (-tsum n g paritySign)
      rw [tsum_add', tsum_add']
      have hn : tsum n g (fun _ => -1) = -tsum n g (fun _ => 1) := by
        exact tsum_neg' _ _ _
      rw [hn]
      cases a <;> simp [sgn] <;> omega

private theorem four_weights {x : Word} (hx : x ∈ labels) :
    4 * w x = 9 + bias x + paritySign x := by
  have hlen : x.length = 14 := mem_words_length hx
  rw [bias_formula, hlen]
  unfold w fullWeight paritySign
  split <;> omega

theorem origin_profile (x : Word) (hx : x ∈ labels) : profile origin x = w x := by
  by_cases hz : bits x = 0
  · simp [profile, hz, zero_bits_weight hz]
  · have hb := weight_bounds hx
    by_cases hp : 0 < w x
    · simp [profile, hz, hp, origin]
    · by_cases hn : w x < 0
      · simp [profile, hz, hp, hn, origin, sgn]
        omega
      · simp [profile, hz, hp, hn]; omega

private theorem tsum_congr (n : Nat) (g : Word) (f h : Word → Int)
    (he : ∀ x ∈ words n, f x = h x) : tsum n g f = tsum n g h := by
  unfold tsum
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [he x hx]

theorem origin_admissible : admissible origin := by
  apply (compatible_iff_walsh_nonnegative origin).mpr
  intro g hg
  have hlen : g.length = 14 := mem_words_length hg
  obtain ⟨hc,hb,hp⟩ := transforms_nonnegative 14 g hlen
  change 0 ≤ tsum 14 g (profile origin)
  have hcalc : tsum 14 g (fun x => 4 * profile origin x) =
      tsum 14 g (fun x => 9 * 1 + bias x + paritySign x) := by
    apply tsum_congr
    intro x hx
    simp only [Int.mul_one]
    rw [origin_profile x hx, four_weights hx]
  rw [tsum_const_mul, tsum_add', tsum_add', tsum_const_mul] at hcalc
  omega

/-- Move a chosen corner to zero by independent physical reflections and tag toggles. -/
def cornerTranslate (p q : BoxPoint) : BoxPoint where
  pos := fun x => if p.pos x = 0 then q.pos x else w x - q.pos x
  tag := fun x => xor (p.tag x) (q.tag x)
  bounded := by
    intro x hx hi
    have h := q.bounded x hx hi
    split <;> omega

theorem cornerTranslate_corner_iff (p q : BoxPoint) :
    corner (cornerTranslate p q) ↔ corner q := by
  constructor <;> intro hh x hx hi <;> specialize hh x hx hi <;>
    by_cases hp : p.pos x = 0 <;> simp [cornerTranslate, hp] at * <;> omega

private theorem cornerTranslate_cost (p q : BoxPoint) (hp : corner p) (g x : Word)
    (hx : x ∈ labels) :
    cost₂ p q g x = cost₂ origin (cornerTranslate p q) g x := by
  by_cases hi : interval x = true
  · obtain h0 | hw := hp x hx hi
    · simp [cost₂, hi, cornerTranslate, origin, h0]
    · by_cases h0 : p.pos x = 0
      · simp [cost₂, hi, cornerTranslate, origin, h0]
      · cases hg : dot g x <;>
          simp [cost₂, hi, cornerTranslate, origin, h0, hw, hg, reflect, Δ] <;> omega
  · by_cases hn : negative x = true
    · cases ht : p.tag x <;> cases hu : q.tag x <;> cases hg : dot g x <;>
        simp [cost₂, hi, hn, square₂, origin, cornerTranslate, ht, hu, hg]
    · simp [cost₂, hi, hn]

theorem corner_separation (rigid : FourierRigidity) (p q : BoxPoint)
    (hp : corner p) (hadj : compatible p q) : corner q := by
  apply (cornerTranslate_corner_iff p q).mp
  apply near_origin_is_corner rigid
  intro g hg
  have he : distance₂ p q g = distance₂ origin (cornerTranslate p q) g := by
    unfold distance₂
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact cornerTranslate_cost p q hp g x hx
  rw [← he]
  exact hadj g hg

private def midBound (x : Word) : Int :=
  if interval x then 2 else if negative x then 4 else 0

private theorem midBound_total : (labels.map midBound).sum = 31886 := by
  change ((words 14).map (fun x => if intervalAt (bits x) then 2
    else if negativeAt (bits x) then 4 else 0)).sum = _
  rw [histogram_correct 14 (fun b => if intervalAt b then 2 else if negativeAt b then 4 else 0)]
  decide

theorem midpoint_admissible : admissible midpoint := by
  intro g _
  have hh : distance₂ midpoint midpoint g ≤ 31886 := by
    rw [← midBound_total]
    apply sum_le
    intro x _
    by_cases hi : interval x = true
    · have hb := Δ_middle (w x) (dot g x)
      simp [cost₂, midBound, hi, midpoint]
      omega
    · by_cases hn : negative x = true
      · cases hg : dot g x <;> simp [cost₂, midBound, hi, hn, midpoint, hg, square₂]
      · simp [cost₂, midBound, hi, hn]
  have hr := box_constants.2.2.2.2
  omega

theorem midpoint_not_corner : ¬ corner midpoint := by
  intro h
  let x : Word := [true, true] ++ List.replicate 12 false
  have hx : x ∈ labels := by
    have hn : x.length = 14 := by decide
    rw [labels, ← hn]
    exact mem_words_of_length x
  have hi : interval x = true := by decide
  have hw : w x = 5 := by decide
  have hv := h x hx hi
  have hh : midpoint.pos x = 2 := by rw [show midpoint.pos x = w x / 2 from rfl, hw]; decide
  omega

theorem origin_corner : corner origin := by
  intro x _ _
  exact Or.inl rfl

/-- Reachability by edges in the admissible orbit model.
Duplicate representations of a vertex are harmless for this separation result. -/
inductive Walk : BoxPoint → BoxPoint → Prop where
  | refl (p : BoxPoint) : Walk p p
  | step {p q t : BoxPoint} : Walk p q → admissible t → compatible q t → Walk p t

theorem walks_preserve_corner (rigid : FourierRigidity) {p q : BoxPoint}
    (walk : Walk p q) (hp : corner p) : corner q := by
  induction walk with
  | refl => exact hp
  | step _ _ he ih => exact corner_separation rigid _ _ ih he

/-- Conditional finite disconnection; this is not a homology theorem. -/
theorem finite_separation (rigid : FourierRigidity) :
    admissible origin ∧ admissible midpoint ∧ ¬ Walk origin midpoint := by
  refine ⟨origin_admissible, midpoint_admissible, ?_⟩
  intro h
  exact midpoint_not_corner (walks_preserve_corner rigid h origin_corner)

/-- Clipping any finite list of coordinate pairs cannot increase Manhattan distance. -/
theorem manhattan_clipping {α : Type} (l : List α)
    (lo hi p q : α → Int) :
    (l.map (fun x => Δ (clamp (lo x) (hi x) (p x))
                    (clamp (lo x) (hi x) (q x)))).sum
      ≤ (l.map (fun x => Δ (p x) (q x))).sum := by
  apply sum_le
  intro x _
  exact clamp_nonexpanding (lo x) (hi x) (p x) (q x)

/-- Every point of the target box is fixed by the same clipping map. -/
theorem clipping_fixes_box {α : Type} (lo hi p : α → Int)
    (h : ∀ x, lo x ≤ p x ∧ p x ≤ hi x) :
    (fun x => clamp (lo x) (hi x) (p x)) = p := by
  funext x
  exact clamp_retract (h x).1 (h x).2

/-- In a fixed relative character move, each square is represented by its first
bit and its parity tag. The second bit is their XOR. -/
def rawCost₂ (p q : BoxPoint) (g : Word) (firstP firstQ : Word → Bool) (x : Word) : Int :=
  if interval x then
    2 * Δ (p.pos x) (reflect (dot g x) (w x) (q.pos x))
  else if negative x then
    2 * (bitDist (firstP x) (firstQ x) +
      bitDist (xor (firstP x) (p.tag x))
              (xor (firstQ x) (xor (q.tag x) (dot g x))))
  else 0

def rawDistance₂ (p q : BoxPoint) (g : Word) (firstP firstQ : Word → Bool) : Int :=
  (labels.map (rawCost₂ p q g firstP firstQ)).sum

theorem square_attains_by_flip (a b v : Bool) :
    2 * (bitDist a (!a) + bitDist (xor a b) (xor (!a) v)) = square₂ b v := by
  cases a <;> cases b <;> cases v <;> decide

/-- The doubled distance formula is genuinely a maximum over all square flips:
it is an upper bound, and the same explicit choice attains all the local bounds. -/
theorem relative_maximum (p q : BoxPoint) (g : Word) (firstP : Word → Bool) :
    (∀ firstQ, rawDistance₂ p q g firstP firstQ ≤ distance₂ p q g) ∧
    (∃ firstQ, rawDistance₂ p q g firstP firstQ = distance₂ p q g) := by
  constructor
  · intro firstQ
    apply sum_le
    intro x _
    by_cases hi : interval x = true
    · simp [rawCost₂, cost₂, hi]
    · by_cases hn : negative x = true
      · simpa [rawCost₂, cost₂, hi, hn] using
          square_bound (firstP x) (p.tag x) (firstQ x) (xor (q.tag x) (dot g x))
      · simp [rawCost₂, cost₂, hi, hn]
  · refine ⟨fun x => !(firstP x), ?_⟩
    unfold rawDistance₂ distance₂
    apply congrArg List.sum
    apply List.map_congr_left
    intro x _
    by_cases hi : interval x = true
    · simp [rawCost₂, cost₂, hi]
    · by_cases hn : negative x = true
      · simpa [rawCost₂, cost₂, hi, hn] using
          square_attains_by_flip (firstP x) (p.tag x) (xor (q.tag x) (dot g x))
      · simp [rawCost₂, cost₂, hi, hn]

/-- The maximal cross-distance of two independent k-bit fibers is k
plus the base distance. This proves the metric step of binary padding. -/
theorem binary_padding_distance (k : Nat) (base : Int) (indices : List α)
    (hlen : indices.length = k) (fixed : α → Bool) :
    (∀ b : α → Bool, base + (indices.map (fun i => bitDist (fixed i) (b i))).sum ≤ base + k) ∧
    (∃ b : α → Bool, base + (indices.map (fun i => bitDist (fixed i) (b i))).sum = base + k) := by
  have hone : (indices.map (fun _ => (1 : Int))).sum = indices.length := by
    clear hlen
    induction indices with
    | nil => rfl
    | cons _ xs ih => simp [ih, Int.add_comm]
  constructor
  · intro b
    have h := sum_le indices (fun i => bitDist (fixed i) (b i)) (fun _ => (1 : Int))
      (fun i _ => by change (if fixed i = b i then (0 : Int) else 1) ≤ 1; split <;> decide)
    omega
  · refine ⟨fun i => !(fixed i), ?_⟩
    have he : (indices.map (fun i => bitDist (fixed i) (!(fixed i)))).sum =
        (indices.map (fun _ => (1 : Int))).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      cases fixed i <;> decide
    change base + (indices.map (fun i => bitDist (fixed i) (!(fixed i)))).sum = base + (k : Int)
    rw [he, hone, hlen]

theorem diagonal_parameters (n : Int) (h : 18462 ≤ n) :
    0 ≤ n - r₀ ∧ (n₀ : Int) + (n - r₀) ≤ n ∧ r₀ + (n - r₀) = n := by
  rw [box_constants.2.2.2.1, box_constants.2.2.2.2]
  omega

#print axioms relative_maximum
#print axioms binary_padding_distance
#print axioms distance_identity
#print axioms finite_separation
#print axioms manhattan_clipping

end Zaremsky
