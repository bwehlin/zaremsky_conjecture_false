import ZaremskyFourier
import ZaremskyHalfPairs
import Mathlib.Data.Fintype.BigOperators

/-! Diagonal four: the spectral half pairing closes quarter-integrality. -/
namespace Zaremsky.DiagonalFour
open Zaremsky.Fourier
open scoped BigOperators

abbrev Label := {w : Word // w ∈ labels}

noncomputable instance : Fintype Label := by
  classical
  exact Fintype.subtype labels.toFinset (fun a => by change a ∈ labels.toFinset ↔ a ∈ labels; simp)

private theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih,
      List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih, ?_⟩
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    intro he; cases he

theorem sum_labels (v : Word → Int) :
    (∑ a : Label, v a.val) = (labels.map v).sum := by
  classical
  have H : ∀ x, x ∈ labels.toFinset ↔ x ∈ labels := by simp
  rw [← Finset.sum_subtype labels.toFinset H]
  exact List.sum_toFinset v (show labels.Nodup from words_nodup 14)

private theorem xor_invol (x u : Word) (h : x.length = u.length) :
    xorWord (xorWord x u) u = x := by
  induction x generalizing u with
  | nil => cases u <;> simp_all [xorWord]
  | cons a x ih =>
    cases u with
    | nil => simp at h
    | cons b u =>
      have hh := ih u (by simpa using h)
      cases a <;> cases b <;> simp [xorWord, hh]

private theorem xor_fixed (x u : Word) (h : x.length = u.length)
    (he : xorWord x u = x) : bits u = 0 := by
  induction x generalizing u with
  | nil => cases u <;> simp_all [bits]
  | cons a x ih =>
    cases u with
    | nil => rfl
    | cons b u =>
      have ht := (List.cons.inj he).2
      have hb : xor a b = a := (List.cons.inj he).1
      have hb' : b = false := by cases a <;> cases b <;> simp_all
      have hh := ih u (by simpa using h) ht
      simp [bits, hb', hh]

private def xorLabel (u a : Label) : Label :=
  ⟨xorWord a.val u.val, by
    have he := xorWord_length a.val u.val
      ((mem_words_length a.property).trans (mem_words_length u.property).symm)
    have hl := he.trans (mem_words_length a.property)
    simpa only [labels,hl] using mem_words_of_length (xorWord a.val u.val)⟩

private theorem xorLabel_invol (u a : Label) : xorLabel u (xorLabel u a) = a := by
  apply Subtype.ext
  exact xor_invol a.val u.val ((mem_words_length a.property).trans (mem_words_length u.property).symm)

def xorEquiv (u : Label) : Label ≃ Label :=
  ⟨xorLabel u, xorLabel u, xorLabel_invol u, xorLabel_invol u⟩

private theorem xorEquiv_ne (u : Label) (hu : 0 < bits u.val) (a : Label) :
    xorEquiv u a ≠ a := by
  intro h
  have he := congrArg Subtype.val h
  have hb := xor_fixed a.val u.val ((mem_words_length a.property).trans (mem_words_length u.property).symm) he
  omega

private theorem bits_zero (t : Word) (h : bits t = 0) :
    t = List.replicate t.length false := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a
    · have he : bits t = 0 := by simpa [bits] using h
      change false :: t = false :: List.replicate t.length false
      exact congrArg (false :: ·) (ih he)
    · simp [bits] at h

theorem mass_one_halves_quarter (f : Word → Int)
    (h0 : f (List.replicate 14 false) = 4)
    (hp : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hp' : ∀ a ∈ labels, f a % 2 = w a % 2) :
    MassOneHalvesQuarter f := by
  intro t ht b htwo a ha hcut
  have ht0 : 0 < bits t := by
    by_cases h : bits t = 0
    · have he := bits_zero t h
      rw [mem_words_length ht] at he
      rw [he, h0] at htwo
      cases b <;> simp [sgn] at htwo
    · omega
  let u : Label := ⟨polarFrequency t, polarFrequency_mem t ht⟩
  let e := xorEquiv u
  let v : Label → Int := fun a => smallHalf f t b a.val
  have huf : ∀ a, e a ≠ a := xorEquiv_ne u (polarFrequency_nonzero t ht ht0)
  have hv : ∀ a, 0 ≤ v a := fun a => smallHalf_nonnegative f t b hp a.val a.property
  obtain ⟨⟨c, hc, hunif⟩, henergy⟩ := smallHalf_pair_shape f t ht b hp hp' h0 htwo
  have hU (a : Label) : v a + v (e a) = 0 ∨ v a + v (e a) = c := hunif a.val a.property
  have hm : (∑ a : Label, v a) = 16384 := by
    change (∑ a : Label, smallHalf f t b a.val) = _
    rw [sum_labels]
    exact smallHalf_mass f t ht b h0 htwo
  have hE : (∑ a : Label, HalfScalars.sq (v a - v (e a))) = 134217728 := by
    let q (a : Word) := HalfScalars.sq (smallHalf f t b a - smallHalf f t b (xorWord a u.val))
    change (∑ a : Label, q a.val) = _
    rw [sum_labels]
    exact henergy
  have h := HalfPairs.paired_quarter e (xorLabel_invol u) huf v hv c hc hU hm hE ⟨a,ha⟩
  change (smallHalf f t b a) % 4096 = 0 at h
  rwa [smallHalf, if_neg hcut] at h

/-- No local classification or flat assumption remains: an integral
PSD kernel of diagonal four with the specified bent parity has its
entire normalized spectrum in quarter units. -/
theorem diagonal_four_quarter (f : Word → Int)
    (h0 : f (List.replicate 14 false) = 4)
    (hp : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hp' : ∀ a ∈ labels, f a % 2 = w a % 2) :
    ∀ a ∈ labels, walsh f a % 4096 = 0 :=
  diagonal_four_quarter_of_halves f h0 hp hp' (mass_one_halves_quarter f h0 hp hp')

#print axioms mass_one_halves_quarter
#print axioms diagonal_four_quarter

end Zaremsky.DiagonalFour
