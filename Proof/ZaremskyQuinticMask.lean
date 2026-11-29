import ZaremskyExcludeNine

namespace Zaremsky.QuinticMask
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight

/-- After the quartic exclusion, a nonzero mask at the next raw step
has degree at most five and is in the strict below-twice-minimum range. -/
theorem candidate (f : Word → Int)
    (h0 : f FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, f a%2=w a%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a % 128=0) ∨
      (degree 5 (fun v : V => ((walsh f (encode v).val / 64 : Int):Bit)) ∧
      512 ≤ (Finset.univ.filter (fun a : Label => (walsh f a.val / 64)%2=1)).card ∧
      (Finset.univ.filter (fun a : Label => (walsh f a.val / 64)%2=1)).card < 1024) := by
  let b (a : Word) := walsh f a / 64
  have hscale (a : Word) (ha : a ∈ labels) : walsh f a=64*b a := by
    have h := ExcludeNine.candidate_raw_divisible_sixty_four f h0 hpar hcap hpos a ha
    dsimp only [b]
    omega
  by_cases hodd : ∃ a ∈ labels, b a%2=1
  · right
    refine ⟨TriangularDegree.denominator_degree 8 (by decide) (by decide) f b hpar hscale,?_,?_⟩
    · change 512 ≤ (Finset.univ.filter (fun a : Label => b a.val%2=1)).card
      rw [DenominatorEleven.filter_count b]
      exact denominator_minweight 8 (by decide) (by decide) f b hpar hscale hodd
    · have h := odd_mask_mass_lt_four f (fun a : Label => b a.val) 64 (by decide) (by decide)
          h0 hpar hpos (fun a => hscale a.val a.property)
      change 64*((Finset.univ.filter (fun a : Label => b a.val%2=1)).card : Int) < 65536 at h
      change (Finset.univ.filter (fun a : Label => b a.val%2=1)).card < 1024
      omega
  · left
    intro a ha
    have h : b a%2≠1 := fun h => hodd ⟨a,ha,h⟩
    rw [hscale a ha]
    omega

#print axioms candidate
end Zaremsky.QuinticMask
