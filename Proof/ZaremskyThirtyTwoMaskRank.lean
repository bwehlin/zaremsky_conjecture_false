import ZaremskyShortMaskRanks

namespace Zaremsky.ThirtyTwoMaskRank
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.QuadraticWeight
open Zaremsky.AffineEvaluationRank Zaremsky.OrthogonalCharts
open Zaremsky.MaskProjection Zaremsky.ShortMaskRanks

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

private theorem step32 {r : A→Bit} {t : A} (s : Step r t) (hw : weight r=32) :
    affineRank r≤10 ∧ (10≤affineRank r → s.j=1 ∨ s.j=8) := by
  have hS := s.size
  have hR := s.rank
  have hP := s.positive
  have hV := s.self
  have h₁ := s.one
  have h₂ := s.two
  have h₃ := s.three
  let k := affineRank r
  let l := affineRank s.q
  let j := s.j
  let v := s.v
  let w := weight s.q
  change k≤10 ∧ (10≤k → j=1 ∨ j=8)
  rw [hw] at hS
  change 32=w+2*j at hS
  change k=1+l+v at hR
  change 0<j at hP
  change 2*v≤j at hV
  change 1≤v → 4≤j at h₁
  change 2≤v → 6≤j at h₂
  change 3≤v → v+4≤j at h₃
  by_cases h : w=0
  · have hL : l=0 := affineRank_zero _ h
    omega
  have hsmall := short s.q s.orth (show 0<w by omega) (show w<32 by omega)
  have H : (w=16 ∧ l=5) ∨ (w=24 ∧ l=7) ∨ (w=28 ∧ l≤8) ∨ (w=30 ∧ l=9) := by
    rcases hsmall with h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inl ⟨h.1,?_⟩))
      rcases h.2 with h|h
      · exact h.le.trans (by decide)
      · exact h.1.le
    · exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩))
  omega

theorem rank_le_nine (r : A→Bit) (hO : Orthogonal 3 r) (hw : weight r=32) :
    affineRank r≤10 := by
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r hO t a ht ha ht'
  exact (step32 s hw).1

/-- A 32-mask spanning at least eight affine dimensions cannot have
at most two pairs in every direction. -/
theorem no_small_multiplicity (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=32)
    (hk : 9≤affineRank r) (hPairs : ∀ t≠(0:A),pairEnds r t≤4) : False := by
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
  have hp := s.positive
  have hJ := s.pairs
  have hM := hPairs t ht
  have hS := s.size
  have h₁ := s.one
  have hR := s.rank
  have hs : weight s.q=28 ∨ weight s.q=30 := by omega
  have hQ := short s.q s.orth (by omega) (by omega)
  have H : ∃ z≠(0:s.B),12≤pairEnds s.q z := by
    rcases hQ with h|h|h|h
    · omega
    · omega
    · rcases h.2 with h'|h'
      · omega
      · exact h'.2
    · obtain ⟨z,hz,hp⟩ := h.2.2
      exact ⟨z,hz,(by decide : 12≤14).trans hp⟩
  obtain ⟨z,hz,hz'⟩ := H
  have H' := s.lift 4 hPairs z hz
  omega

/-- A rank-nine 32-mask has a projection with eight paired centers,
and the normal evaluation code has rank four there. -/
theorem eight_pair_projection (r : A→Bit) (ho : Orthogonal 3 r)
    (hw : weight r=32) (hk : 10≤affineRank r) : ∃ (t : A) (s : Step r t),s.j=8 ∧ s.v=4 := by
  classical
  have H : ∃ (t : A) (s : Step r t),s.j=8 := by
    by_cases h : ∃ (t : A) (s : Step r t),s.j=8
    · exact h
    exfalso
    apply no_small_multiplicity r ho hw (by omega)
    intro t ht
    by_cases hP : 0<pairEnds r t
    · obtain ⟨s⟩ := along_positive r ho t ht hP
      have hC := (step32 s hw).2 hk
      have h8 : s.j≠8 := fun he=>h ⟨t,s,he⟩
      have hJ := hC.resolve_right h8
      have hh := s.pairs
      omega
    · omega
  obtain ⟨t,s,hj⟩ := H
  have hS := s.size
  have hR := s.rank
  have hV := s.self
  have hsmall : weight s.q=16 := by omega
  have H := short s.q s.orth (by omega) (by omega)
  rcases H with H|H|H|H
  · exact ⟨t,s,hj,by omega⟩
  all_goals omega

#print axioms rank_le_nine
#print axioms eight_pair_projection
end Zaremsky.ThirtyTwoMaskRank
