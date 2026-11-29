import ZaremskyExcludeTen

namespace Zaremsky.TriangularDegree
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.QuadraticPolar
open Zaremsky.CubicSlices Zaremsky.TailContainer Zaremsky.DiagonalFour

/-- Multilinear triangular polynomials of any prescribed degree. -/
inductive Poly : Nat → Nat → Type
  | constant {r n : Nat} (b : Int) : Poly r n
  | step {r n : Nat} (tail : Poly (r+1) n) (lead : Poly r n) : Poly (r+1) (n+1)

def Poly.eval : Poly r n → Word → Int
  | .constant b, _ => b
  | .step t p, a::x => t.eval x + (if a then p.eval x else 0)
  | .step t _, [] => t.eval []

private theorem fixed (x : Word) (f : Word → Int) :
    difference (x.map some) f = f x := by
  induction x generalizing f with
  | nil => rfl
  | cons b x ih => exact ih _

private theorem fixed_count (x : Word) : diffCount (x.map some) = 0 := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [diffCount] using ih

theorem exists_poly (r n : Nat) (f : Word → Int) (hf : lowDegree n r f) :
    ∃ q : Poly r n, ∀ x : Word, x.length=n → f x % 2 = q.eval x % 2 := by
  induction n generalizing r f with
  | zero =>
    refine ⟨.constant (f []),fun x hx => ?_⟩
    cases x <;> simp_all [Poly.eval]
  | succ n ih =>
    have hF : lowDegree n r (fun x => f (false::x)) := by
      intro p hp hc
      exact hf (some false::p) (by simp [hp]) hc
    obtain ⟨q,hq⟩ := ih r _ hF
    let δ (x : Word) := f (true::x)-f (false::x)
    cases r with
    | zero =>
      cases q with
      | constant c =>
        refine ⟨.constant c,fun x hx => ?_⟩
        cases x with
        | nil => simp at hx
        | cons a x =>
          have hX : x.length=n := by simpa using hx
          have h0 := hq x hX
          have hδ := hf (none::x.map some) (by simp [hX]) (by simp [diffCount,fixed_count])
          change difference (x.map some) δ % 2=0 at hδ
          rw [fixed] at hδ
          change (f (true::x)-f (false::x))%2=0 at hδ
          cases a <;> simp [Poly.eval] at h0 ⊢ <;> omega
    | succ r =>
      have hδ : lowDegree n r δ := by
        intro p hp hc
        exact hf (none::p) (by simp [hp]) (by simp [diffCount,hc])
      obtain ⟨p,hp⟩ := ih r _ hδ
      refine ⟨.step q p,fun x hx => ?_⟩
      cases x with
      | nil => simp at hx
      | cons a x =>
        have hX : x.length=n := by simpa using hx
        have h0 := hq x hX
        have h1 := hp x hX
        change (f (true::x)-f (false::x))%2=p.eval x %2 at h1
        cases a <;> simp [Poly.eval] <;> omega

private def head (n : Nat) : (Fin (n+1) → Bit) →+ Bit :=
  { toFun := fun p => p 0, map_zero' := rfl, map_add' := fun _ _ => rfl }

private def tail (n : Nat) : (Fin (n+1) → Bit) →+ (Fin n → Bit) :=
  { toFun := fun p i => p i.succ, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem degree_poly {r n : Nat} (q : Poly r n) :
    degree r (fun v : Fin n → Bit => (q.eval (bitsWord v) : Bit)) := by
  induction q with
  | @constant r n b => exact degree_const r (b:Bit)
  | @step r n p q hp hq =>
    have ha := degree_affine_pull (r+1) hp (tail n) 0
    have hb := degree_affine_pull r hq (tail n) 0
    simp only [zero_add] at ha hb
    have hh := degree_add (r+1) ha (degree_mul_linear r hb (head n))
    convert hh using 1
    funext v
    simp only [bitsWord,List.ofFn_succ,Poly.eval,Int.cast_add]
    change (p.eval (bitsWord (tail n v)):Bit) +
      ((if encodeBool (v 0) then q.eval (bitsWord (tail n v)) else 0 : Int):Bit) =
        (p.eval (bitsWord (tail n v)):Bit)+v 0*(q.eval (bitsWord (tail n v)):Bit)
    have hc : ∀ b : Bit, b=0 ∨ b=1 := by decide
    rcases hc (v 0) with hz|hz <;> simp [hz,encodeBool,show (1:Bit)≠0 by decide]

/-- The odd Walsh mask at any still-relevant normalized denominator
has an invariant degree bound, not only a coordinatewise difference bound. -/
theorem denominator_degree (d : Nat) (hdlo : 3 ≤ d) (hdhi : d ≤ 13)
    (f spectrum : Word → Int) (hpar : ∀ x ∈ labels, f x%2=w x%2)
    (hscale : ∀ x ∈ labels, walsh f x = (2:Int)^(14-d)*spectrum x) :
    degree (13-d) (fun v : V => (spectrum (encode v).val : Bit)) := by
  have hdeg : lowDegree 14 (13-d) spectrum := by
    intro p hp hc
    have hh := plan_length p
    apply denominator_mask p hp (by omega) f spectrum hpar
    intro a ha
    rw [show diffCount p = 14-d by omega]
    exact hscale a ha
  obtain ⟨q,hq⟩ := exists_poly _ _ _ hdeg
  have he (v : V) : (spectrum (encode v).val : Bit) = (q.eval (bitsWord v) : Bit) := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr
    exact hq _ (mem_words_length (encode v).property)
  rw [funext he]
  exact degree_poly q

/-- Denominator 2^9 has an actual quartic odd mask at the checked raw
step 32, with support strictly below twice the minimum. -/
theorem next_mask (f : Word → Int)
    (h0 : f FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, f a%2=w a%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a % 64=0) ∨
      (degree 4 (fun v : V => ((walsh f (encode v).val / 32 : Int):Bit)) ∧
      1024 ≤ (Finset.univ.filter (fun a : Label => (walsh f a.val / 32)%2=1)).card ∧
      (Finset.univ.filter (fun a : Label => (walsh f a.val / 32)%2=1)).card < 2048) := by
  let b (a : Word) := walsh f a / 32
  have hscale (a : Word) (ha : a ∈ labels) : walsh f a=32*b a := by
    have h := ExcludeTen.candidate_raw_divisible_thirty_two f h0 hpar hcap hpos a ha
    dsimp only [b]
    omega
  by_cases hodd : ∃ a ∈ labels, b a%2=1
  · right
    refine ⟨denominator_degree 9 (by decide) (by decide) f b hpar hscale,?_,?_⟩
    · change 1024 ≤ (Finset.univ.filter (fun a : Label => b a.val%2=1)).card
      rw [DenominatorEleven.filter_count b]
      exact denominator_minweight 9 (by decide) (by decide) f b hpar hscale hodd
    · have h := odd_mask_mass_lt_four f (fun a : Label => b a.val) 32 (by decide) (by decide)
          h0 hpar hpos (fun a => hscale a.val a.property)
      have h' : 32*((Finset.univ.filter (fun a : Label => b a.val%2=1)).card : Int) < 65536 := h
      change (Finset.univ.filter (fun a : Label => b a.val%2=1)).card < 2048
      omega
  · left
    intro a ha
    have h : b a%2≠1 := fun h => hodd ⟨a,ha,h⟩
    rw [hscale a ha]
    omega

#print axioms denominator_degree
#print axioms next_mask
end Zaremsky.TriangularDegree
