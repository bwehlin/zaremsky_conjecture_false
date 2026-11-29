import ZaremskyDiagonalFour

namespace Zaremsky.FlatRemoval

open Zaremsky Zaremsky.Fourier

def origin : Word := List.replicate 14 false

def spike (t : Word) (k : Int) (x : Word) : Int := if x = t then k else 0

theorem origin_mem : origin ∈ labels := by
  simpa [origin, labels] using mem_words_of_length origin

private theorem dot_zero_right (g : Word) (n : Nat) :
    dot g (List.replicate n false) = false := by
  induction g generalizing n with
  | nil => simp [dot]
  | cons b g ih => cases n <;> simp [List.replicate_succ, dot, ih]

@[simp] theorem chi_origin (g : Word) : χ g origin = 1 := by
  change sgn (dot g (List.replicate 14 false)) = 1
  rw [dot_zero_right]
  rfl

/-- Any even, integral baseline of diagonal two, if dominated, leaves
a nonnegative spectrum in quarter units. -/
theorem removal_congruence (f base : Word → Int)
    (hf : f origin = 6) (hb : base origin = 2)
    (hp : ∀ a ∈ labels, f a % 2 = w a % 2)
    (he : ∀ a ∈ labels, base a % 2 = 0)
    (hd : ∀ a ∈ labels, walsh base a ≤ walsh f a) :
    ∀ a ∈ labels, (walsh f a - walsh base a) % 4096 = 0 := by
  let r : Word → Int := fun a => f a - base a
  have h0 : r origin = 4 := by simp [r, hf, hb]
  have hn (a : Word) (ha : a ∈ labels) : 0 ≤ walsh r a := by
    simp only [r, walsh_sub _ _ _ ha]
    have h := hd a ha
    omega
  have hpar (a : Word) (ha : a ∈ labels) : r a % 2 = w a % 2 := by
    simp only [r]
    have h := hp a ha
    have h' := he a ha
    omega
  intro a ha
  simpa only [r, walsh_sub _ _ _ ha] using
    DiagonalFour.diagonal_four_quarter r h0 hn hpar a ha

theorem uniform_removal (f : Word → Int) (hf : f origin = 6)
    (hp : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hd : ∀ a ∈ labels, 2 ≤ walsh f a) :
    ∀ a ∈ labels, walsh f a % 4096 = 2 := by
  have hsp (a : Word) : walsh (spike origin 2) a = 2 := by
    change walsh (fun x => if x = origin then 2 else 0) a = 2
    rw [walsh_spike origin origin_mem, chi_origin]
    decide
  have h := removal_congruence f (spike origin 2) hf (by simp [spike]) hp
    (fun a _ => by by_cases h : a = origin <;> simp [spike, h])
    (fun a ha => by simpa [hsp] using hd a ha)
  intro a ha
  specialize h a ha
  rw [hsp] at h
  omega

def hyperBaseline (t : Word) (b : Bool) (x : Word) : Int :=
  spike origin 2 x + spike t (2 * sgn b) x

theorem hyperBaseline_walsh (t : Word) (ht : t ∈ labels) (b : Bool)
    (a : Word) (ha : a ∈ labels) :
    walsh (hyperBaseline t b) a = if dot a t = b then 4 else 0 := by
  unfold hyperBaseline
  rw [walsh_add _ _ _ ha]
  change walsh (fun x => if x = origin then 2 else 0) a +
    walsh (fun x => if x = t then 2 * sgn b else 0) a = _
  rw [walsh_spike origin origin_mem, walsh_spike t ht, chi_origin]
  unfold χ
  cases b <;> cases dot a t <;> decide

theorem hyperplane_removal (f : Word → Int) (hf : f origin = 6)
    (hp : ∀ a ∈ labels, f a % 2 = w a % 2)
    (t : Word) (ht : t ∈ labels) (ht0 : t ≠ origin) (b : Bool)
    (hd : ∀ a ∈ labels, (if dot a t = b then 4 else 0) ≤ walsh f a) :
    ∀ a ∈ labels, walsh f a % 4096 = if dot a t = b then 4 else 0 := by
  have h := removal_congruence f (hyperBaseline t b) hf
    (by simp [hyperBaseline, spike, Ne.symm ht0]) hp
    (fun a _ => by
      by_cases ha : a = origin <;> by_cases hb : a = t <;> cases b <;>
        simp only [hyperBaseline, spike, ha, hb, ht0, Ne.symm ht0, ite_true, ite_false, sgn] <;> decide)
    (fun a ha => by rw [hyperBaseline_walsh t ht b a ha]; exact hd a ha)
  intro a ha
  specialize h a ha
  rw [hyperBaseline_walsh t ht b a ha] at h
  by_cases hb : dot a t = b <;> simp only [hb, ite_true, ite_false] at h ⊢ <;> omega

/-- A mass-two atom itself is a removable flat. If a candidate has
such an atom, its full spectrum is quarter-integral, before imposing
any of the caps. -/
theorem heavy_atom_quarter (f : Word → Int)
    (hf : f origin = 6) (hp : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hn : ∀ a ∈ labels, 0 ≤ walsh f a)
    (t : Word) (ht : t ∈ labels) (hm : 32768 ≤ walsh f t) :
    ∀ a ∈ labels, walsh f a % 4096 = 0 := by
  let b : Word → Int := fun a => 2 * χ a t
  have hbase (a : Word) (ha : a ∈ labels) :
      walsh b a = if a = t then 32768 else 0 := by
    have hfun : b = walsh (spike t 2) := by
      funext x
      exact (walsh_spike t ht 2 x).symm
    rw [hfun, walsh_involution _ a ha]
    by_cases he : a = t <;> simp [spike,he]
  have hB : b origin = 2 := by
    have hh (n : Nat) (x : Word) : dot (List.replicate n false) x = false := by
      induction n generalizing x with
      | zero => simp [dot]
      | succ n ih => cases x <;> simp [List.replicate_succ, dot, ih]
    change 2 * sgn (dot (List.replicate 14 false) t) = 2
    rw [hh]
    decide
  have h := removal_congruence f b hf hB hp (fun a _ => by change (2 * χ a t) % 2 = 0; omega)
    (fun a ha => by rw [hbase _ ha]; by_cases he : a = t <;> simp [he,hm,hn a ha])
  intro a ha
  specialize h a ha
  rw [hbase a ha] at h
  by_cases he : a = t
  · subst a
    simp only [ite_true, eq_self] at h
    omega
  · simp only [he, ite_false, Int.sub_zero] at h
    exact h

#print axioms heavy_atom_quarter
#print axioms removal_congruence
#print axioms uniform_removal
#print axioms hyperplane_removal

end Zaremsky.FlatRemoval
