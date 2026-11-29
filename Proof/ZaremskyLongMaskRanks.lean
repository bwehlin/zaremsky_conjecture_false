import ZaremskyShortMaskSharp

namespace Zaremsky.LongMaskRanks
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.QuadraticWeight
open Zaremsky.MaskProjection Zaremsky.ShortMaskRanks Zaremsky.ShortMaskSharp

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

theorem stats_through38 (q : A→Bit) (ho : Orthogonal 3 q) (h : weight q≤38)
    (hEven : 2∣weight q) :
    (weight q=0 ∧ affineRank q=0) ∨ (weight q=16 ∧ affineRank q=5) ∨
    (weight q=24 ∧ affineRank q=7) ∨ (weight q=28 ∧ affineRank q≤8) ∨
    (weight q=30 ∧ affineRank q=9) ∨ (weight q=32 ∧ affineRank q≤10) ∨
    (weight q=34 ∧ affineRank q≤9) ∨ (weight q=36 ∧ affineRank q≤10) ∨
    (weight q=38 ∧ affineRank q≤11) := by
  by_cases hq : weight q<32
  · have H := small_stats q ho hq
    rcases H with H|H|H|H|H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inl H))
    · exact Or.inr (Or.inr (Or.inr (Or.inl H)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl H))))
  have hs : weight q=32 ∨ weight q=34 ∨ weight q=36 ∨ weight q=38 := by omega
  rcases hs with hs|hs|hs|hs
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,ThirtyTwoMaskRank.rank_le_nine q ho hs⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,rank34 q ho hs⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs,rank36 q ho hs⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hs,rank38 q ho hs⟩))))))))

private theorem step40 {r : A→Bit} {t : A} (s : Step r t) (hw : weight r=40) :
    affineRank r≤12 ∧ (12≤affineRank r → s.j=1 ∨ s.j=4 ∨ s.j=8 ∨ s.j=12) := by
  have hS := s.size
  have hR := s.rank
  have hP := s.positive
  have hV := s.self
  have h₁ := s.one
  have h₂ := s.two
  have h₃ := s.three
  have H := stats_through38 s.q s.orth (by omega) (by omega)
  omega

theorem rank40 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=40) : affineRank r≤12 := by
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
  exact (step40 s hw).1

theorem pairs40 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=40)
    (hk : 12≤affineRank r) (hM : ∀ t≠(0:A), pairEnds r t≤4) :
    ∀ t≠(0:A),pairEnds r t≤2 := by
  intro t ht
  by_cases hp : 0<pairEnds r t
  · obtain ⟨s⟩ := along_positive r ho t ht hp
    have h := (step40 s hw).2 hk
    have hE := s.pairs
    have H := hM t ht
    omega
  · omega

private theorem step42 {r : A→Bit} {t : A} (s : Step r t) (hw : weight r=42) :
    affineRank r≤13 ∧ (13≤affineRank r → s.j=1 ∧ weight s.q=40 ∧ 12≤affineRank s.q) := by
  have hS := s.size
  have hR := s.rank
  have hP := s.positive
  have hV := s.self
  have h₁ := s.one
  have h₂ := s.two
  have h₃ := s.three
  by_cases h : weight s.q≤38
  · have H := stats_through38 s.q s.orth h (by omega)
    omega
  have hq : weight s.q=40 := by omega
  have H := rank40 s.q s.orth hq
  omega

theorem rank42_weak (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=42) : affineRank r≤13 := by
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
  exact (step42 s hw).1

theorem rank42_projections (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=42)
    (hk : 13≤affineRank r) :
    (∀ t≠(0:A),pairEnds r t≤2) ∧
    (∀ (t : A) (s : Step r t),s.j=1 ∧ ∀ z≠(0:s.B),pairEnds s.q z≤2) := by
  have hM : ∀ t≠(0:A),pairEnds r t≤2 := by
    intro t ht
    by_cases hp : 0<pairEnds r t
    · obtain ⟨s⟩ := along_positive r ho t ht hp
      have hs := ((step42 s hw).2 hk).1
      rw [s.pairs,hs]
    · omega
  refine ⟨hM,fun t s=>?_⟩
  obtain ⟨hj,hW,hR⟩ := (step42 s hw).2 hk
  exact ⟨hj,pairs40 s.q s.orth hW hR (s.lift 2 hM)⟩

#print axioms rank40
#print axioms rank42_projections
end Zaremsky.LongMaskRanks
