import ZaremskyExcludeEleven

namespace Zaremsky.DenominatorTen
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer

/-- A triangular binary cubic: each leading bit multiplies a quadratic
on the later bits. -/
inductive Cubic : Nat → Type
  | constant (b : Int) : Cubic 0
  | step {n : Nat} (tail : Cubic n) (head : Quad n) : Cubic (n+1)

def Cubic.eval : Cubic n → Word → Int
  | .constant b, _ => b
  | .step c q, a :: x => c.eval x + (if a then q.eval x else 0)
  | .step c _, [] => c.eval []

theorem cubic_of_order_four (n : Nat) (f : Word → Int)
    (hd : ∀ p : Plan, p.length = n → diffCount p = 4 → difference p f % 2 = 0) :
    ∃ c : Cubic n, ∀ x : Word, x.length = n → f x % 2 = c.eval x % 2 := by
  induction n generalizing f with
  | zero =>
    refine ⟨.constant (f []), ?_⟩
    intro x hx
    cases x <;> simp_all [Cubic.eval]
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih (fun x => f (false :: x)) (fun p hp hz => by
      exact hd (some false :: p) (by simp [hp]) hz)
    let δ : Word → Int := fun x => f (true :: x) - f (false :: x)
    obtain ⟨q,hq⟩ := quadratic_of_order_three n δ (fun p hp hz => by
      exact hd (none :: p) (by simp [hp]) (by simp [diffCount,hz]))
    refine ⟨.step c q,?_⟩
    intro x hx
    cases x with
    | nil => simp at hx
    | cons b x =>
      simp only [List.length_cons,Nat.succ.injEq] at hx
      have h0 := hc x hx
      have h1 := hq x hx
      change (f (true :: x) - f (false :: x)) % 2 = q.eval x % 2 at h1
      cases b <;> simp [Cubic.eval] <;> omega

theorem denominator10_cubic_mask (f spectrum : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hscale : ∀ x ∈ labels, walsh f x = 16 * spectrum x) :
    ∃ c : Cubic 14, ∀ g ∈ labels, spectrum g % 2 = c.eval g % 2 := by
  have hd : ∀ p : Plan, p.length = 14 → diffCount p = 4 → difference p spectrum % 2 = 0 := by
    intro p hp hc
    have he := plan_length p
    apply denominator_mask p hp (by omega) f spectrum hpar
    intro x hx
    rw [hc]
    exact hscale x hx
  obtain ⟨c,hc⟩ := cubic_of_order_four 14 spectrum hd
  exact ⟨c,fun g hg => hc g (mem_words_length hg)⟩

/-- If the next raw step is not divisible by 32, its odd mask is a
nonzero cubic with weight at least 2048 but strictly below 4096. -/
theorem candidate_branch (f : Word → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a % 32 = 0) ∨
      ∃ c : Cubic 14, (∀ a ∈ labels, (walsh f a / 16) % 2 = c.eval a % 2) ∧
        2048 ≤ (Finset.univ.filter (fun a : Label => (walsh f a.val / 16) % 2 = 1)).card ∧
        (Finset.univ.filter (fun a : Label => (walsh f a.val / 16) % 2 = 1)).card < 4096 := by
  let b := fun a => walsh f a / 16
  have hscale (a : Word) (ha : a ∈ labels) : walsh f a = 16*(b a) := by
    have h := ExcludeEleven.candidate_raw_divisible_sixteen f h0 hpar hcap hpos a ha
    dsimp [b]
    omega
  by_cases h : ∃ a ∈ labels, b a % 2 = 1
  · right
    obtain ⟨c,hc⟩ := denominator10_cubic_mask f b hpar hscale
    refine ⟨c,hc,?_,?_⟩
    · change 2048 ≤ (Finset.univ.filter (fun a : Label => b a.val % 2 = 1)).card
      rw [DenominatorEleven.filter_count b]
      exact denominator_minweight 10 (by decide) (by decide) f b hpar hscale h
    · have hm := odd_mask_mass_lt_four f (fun a : Label => b a.val) 16 (by decide)
        (by decide) h0 hpar hpos (fun a => hscale a.val a.property)
      have hn : 16 * ((Finset.univ.filter (fun a : Label => b a.val % 2 = 1)).card : Int) < 65536 := hm
      change (Finset.univ.filter (fun a : Label => b a.val % 2 = 1)).card < 4096
      omega
  · left
    intro a ha
    have ho : b a % 2 ≠ 1 := fun he => h ⟨a,ha,he⟩
    rw [hscale a ha]
    omega

#print axioms candidate_branch
end Zaremsky.DenominatorTen
