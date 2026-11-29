import ZaremskyTailContainer
import ZaremskyMaskDistance
import ZaremskyRecoveryCandidate

namespace Zaremsky.DenominatorEleven
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer

theorem filter_count (spectrum : Word → Int) :
    (Finset.univ.filter (fun x : Label => spectrum x.val % 2 = 1)).card =
      parityWeight 14 spectrum := by
  classical
  let pred (x : Word) : Prop := spectrum x % 2 = 1
  have h := sum_labels (fun x => if pred x then (1:Int) else 0)
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have hcount (l : List Word) :
      (l.map (fun x => if pred x then (1:Int) else 0)).sum =
        ((l.filter (fun x => decide (spectrum x % 2 = 1))).length : Int) := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : pred x
      · have hx' : spectrum x % 2 = 1 := hx
        simp [hx,hx',ih,Int.add_comm]
      · have hx' : spectrum x % 2 ≠ 1 := hx
        simp [hx,hx',ih]
  rw [hcount] at h
  exact_mod_cast h

/-- The largest denominator not yet excluded can only be realized by
a nonzero quadratic odd mask entirely below half the spectrum. -/
theorem candidate_branch (f : Word → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a % 16 = 0) ∨
      ∃ q : Quad 14, (∀ a ∈ labels, (walsh f a / 8) % 2 = q.eval a % 2) ∧
        4096 ≤ (Finset.univ.filter (fun a : Label => (walsh f a.val / 8) % 2 = 1)).card ∧
        (Finset.univ.filter (fun a : Label => (walsh f a.val / 8) % 2 = 1)).card < 8192 := by
  let b := fun a => walsh f a / 8
  have hscale (a : Word) (ha : a ∈ labels) : walsh f a = 8*(b a) := by
    have h := SparseBaseline.candidate_raw_divisible_eight f h0 hpar hcap hpos a ha
    dsimp [b]
    omega
  by_cases h : ∃ a ∈ labels, b a % 2 = 1
  · right
    obtain ⟨q,hq⟩ := denominator11_quadratic_mask f b hpar hscale
    refine ⟨q,hq,?_,?_⟩
    · change 4096 ≤ (Finset.univ.filter (fun a : Label => b a.val % 2 = 1)).card
      rw [filter_count b]
      exact denominator_minweight 11 (by decide) (by decide) f b hpar hscale h
    · exact denominator_eleven_mask_small f (fun a : Label => b a.val) h0 hpar hpos
        (fun a => hscale a.val a.property)
  · left
    intro a ha
    have ho : b a % 2 ≠ 1 := fun he => h ⟨a,ha,he⟩
    rw [hscale a ha]
    omega

/-- A twelve-flat cannot be contained in the odd mask at raw step eight;
this will exclude the polar-rank-two case of the quadratic normal form. -/
theorem cannot_cover_twelve_flat (f : Word → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a)
    (A : AffineBaseline.IndexedFlat (Fin 12 → AffineBaseline.Bit))
    (hcover : ∀ p, 8 ≤ walsh f (AffineBaseline.point A p).val) : False := by
  classical
  have hk : (8:Int) * (Fintype.card (Fin 12 → AffineBaseline.Bit) : Int) = 32768 := by
    rw [Fintype.card_pi_const,ZMod.card]
    decide
  have hinj : Function.Injective (AffineBaseline.point A) := by
    intro p q hh
    have he (v : Fin 12 → AffineBaseline.Bit) :
        AffineBaseline.point A v = xorEquiv A.center (A.shift v) := by
      apply Subtype.ext
      change xorWord A.center.val (A.shift v).val = xorWord (A.shift v).val A.center.val
      have H (x y : Word) : xorWord x y = xorWord y x := by
        induction x generalizing y with
        | nil => cases y <;> rfl
        | cons a x ih =>
          cases y with
          | nil => rfl
          | cons b y => cases a <;> cases b <;> simp [xorWord,ih]
      exact H _ _
    rw [he,he] at hh
    exact A.shift_injective ((xorEquiv A.center).injective hh)
  have hdom (a : Word) (ha : a ∈ labels) :
      walsh (AffineBaseline.physical A) a ≤ walsh f a := by
    rw [AffineBaseline.raw_baseline A 8 hk a ha]
    by_cases h : ∃ p, a = (AffineBaseline.point A p).val
    · obtain ⟨p,hp⟩ := h
      rw [Finset.sum_eq_single p]
      · rw [ite_eq_left hp,hp]
        exact hcover p
      · intro q _ hq
        exact ite_eq_right (fun h => hq (hinj (Subtype.ext (h.symm.trans hp))))
      · simp
    · have hh (p : Fin 12 → AffineBaseline.Bit) : a ≠ (AffineBaseline.point A p).val :=
        fun he => h ⟨p,he⟩
      simpa only [hh,ite_false,Finset.sum_const_zero] using hpos a ha
  have h := RecoveryCandidate.dominated_flat_dimension_le_six A f h0 hpar hcap hdom
  omega

#print axioms cannot_cover_twelve_flat
#print axioms candidate_branch
end Zaremsky.DenominatorEleven
