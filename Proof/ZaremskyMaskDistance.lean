import ZaremskyFourier

/-!
Minimum-weight bound for Boolean functions described by mixed differences.
This proves the usual Reed–Muller minimum distance by binary slicing.
It is not the below-twice-minimum classification.
-/
namespace Zaremsky.Fourier

def parityWeight (n : Nat) (f : Word → Int) : Nat :=
  ((words n).filter (fun x => decide (f x % 2 = 1))).length

def lowDegree (n r : Nat) (f : Word → Int) : Prop :=
  ∀ p : Plan, p.length = n → diffCount p = r+1 → difference p f % 2 = 0

private theorem fixed_eval (x : Word) (f : Word → Int) :
    difference (x.map some) f = f x := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih => exact ih _

private theorem fixed_diff (x : Word) : diffCount (x.map some) = 0 := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [diffCount] using ih

private theorem slice_weight (n : Nat) (f : Word → Int) :
    parityWeight (n+1) f =
      parityWeight n (fun x => f (false::x)) + parityWeight n (fun x => f (true::x)) := by
  simp [parityWeight, words, List.filter_map, Function.comp_def]

private theorem weight_pos (n : Nat) (f : Word → Int)
    (h : ∃ x ∈ words n, f x % 2 = 1) : 0 < parityWeight n f := by
  obtain ⟨x,hx,hf⟩ := h
  apply List.length_pos_of_mem (a := x)
  simp [hx,hf]

private theorem filter_length_compare (a : List α) (f g h : α → Bool)
    (le : ∀ x, f x = true → g x = true ∨ h x = true) :
    (a.filter f).length ≤ (a.filter g).length + (a.filter h).length := by
  induction a with
  | nil => simp
  | cons a l ih =>
    cases hf : f a <;> cases hg : g a <;> cases hh : h a <;>
      simp only [List.filter_cons, hf, hg, hh, Bool.false_eq_true, ite_false, ite_true,
        List.length_cons] <;> try omega
    rcases le a hf with h' | h' <;> simp_all

private theorem diff_weight (n : Nat) (f : Word → Int) :
    parityWeight n (fun x => f (true::x) - f (false::x)) ≤
      parityWeight n (fun x => f (false::x)) + parityWeight n (fun x => f (true::x)) := by
  apply filter_length_compare
  intro x h
  simp only [decide_eq_true_eq] at h ⊢
  omega

private theorem odd_head (n : Nat) (f : Word → Int)
    (h : ∃ x ∈ words (n+1), f x % 2 = 1) :
    ∃ x ∈ words n, (f (false::x) % 2 = 1 ∨ f (true::x) % 2 = 1) := by
  obtain ⟨x,hx,hf⟩ := h
  simp only [words, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
  · exact ⟨y,hy,Or.inl hf⟩
  · exact ⟨y,hy,Or.inr hf⟩

theorem degree_minweight (n r : Nat) (f : Word → Int)
    (hd : lowDegree n r f) (hne : ∃ x ∈ words n, f x % 2 = 1) :
    2^(n-r) ≤ parityWeight n f := by
  induction n generalizing r f with
  | zero =>
    have h := weight_pos 0 f hne
    simp only [Nat.zero_sub, Nat.pow_zero]; exact h
  | succ n ih =>
    by_cases hr : n+1 ≤ r
    · have h := weight_pos (n+1) f hne
      have he : n+1-r = 0 := by omega
      simp only [he, Nat.pow_zero]; exact h
    · have hf0 : lowDegree n r (fun x => f (false::x)) := by
        intro p hp hc
        exact hd (some false::p) (by simp [hp]) (by simpa only [diffCount] using hc)
      by_cases hδ : ∃ x ∈ words n, (f (true::x)-f (false::x)) % 2 = 1
      · cases r with
        | zero =>
          obtain ⟨x,hx,hx'⟩ := hδ
          have hl := mem_words_length hx
          have hh := hd (none :: x.map some) (by simp [hl]) (by simp [diffCount, fixed_diff])
          change difference (x.map some) (fun y => f (true::y)-f (false::y)) % 2 = 0 at hh
          rw [fixed_eval] at hh
          omega
        | succ r' =>
          have hdeg : lowDegree n r' (fun x => f (true::x)-f (false::x)) := by
            intro p hp hc
            exact hd (none::p) (by simp [hp]) (by simp [diffCount, hc])
          have hl := ih r' _ hdeg hδ
          have he : n+1-(r'+1) = n-r' := by omega
          rw [he, slice_weight]
          exact Nat.le_trans hl (diff_weight n f)
      · have he (x : Word) (hx : x ∈ words n) : f (false::x) % 2 = f (true::x) % 2 := by
          have hno : (f (true::x)-f (false::x)) % 2 ≠ 1 := fun hh => hδ ⟨x,hx,hh⟩
          omega
        have h0 : ∃ x ∈ words n, f (false::x) % 2 = 1 := by
          obtain ⟨x,hx,h⟩ := odd_head n f hne
          exact ⟨x,hx,h.elim id (fun h' => (he x hx).trans h')⟩
        have hw : parityWeight n (fun x => f (false::x)) =
            parityWeight n (fun x => f (true::x)) := by
          unfold parityWeight
          apply congrArg List.length
          apply List.filter_congr
          intro x hx
          rw [he x hx]
        have hl := ih r _ hf0 h0
        have hr' : n+1-r = n-r+1 := by omega
        rw [hr', Nat.pow_succ, slice_weight, ← hw]
        omega

/-- At dyadic denominator 2^d, a nonzero odd mask has at least
2^(d+1) entries. The arithmetic intentionally stays in Int and Nat. -/
theorem denominator_minweight (d : Nat) (hdlo : 3 ≤ d) (hdhi : d ≤ 13)
    (f spectrum : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hscale : ∀ x ∈ labels, walsh f x = (2 : Int)^(14-d) * spectrum x)
    (hodd : ∃ x ∈ labels, spectrum x % 2 = 1) :
    2^(d+1) ≤ parityWeight 14 spectrum := by
  have hdeg : lowDegree 14 (13-d) spectrum := by
    intro p hp hc
    have he := plan_length p
    apply denominator_mask p hp (by omega) f spectrum hpar
    intro x hx
    rw [show diffCount p = 14-d by omega]
    exact hscale x hx
  have h := degree_minweight 14 (13-d) spectrum hdeg hodd
  rwa [show 14-(13-d) = d+1 by omega] at h

#print axioms denominator_minweight
end Zaremsky.Fourier
