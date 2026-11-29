import ZaremskyCenterObstructions

namespace Zaremsky.ShortMaskSharp
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.QuadraticWeight
open Zaremsky.MaskProjection Zaremsky.ShortMaskRanks Zaremsky.CenterObstructions

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

theorem small_stats (q : A→Bit) (ho : Orthogonal 3 q) (hs : weight q<32) :
    (weight q=0 ∧ affineRank q=0) ∨ (weight q=16 ∧ affineRank q=5) ∨
    (weight q=24 ∧ affineRank q=7) ∨ (weight q=28 ∧ affineRank q≤8) ∨
    (weight q=30 ∧ affineRank q=9) := by
  by_cases hw : weight q=0
  · exact Or.inl ⟨hw,affineRank_zero q hw⟩
  rcases short q ho (by omega) hs with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,?_⟩)))
    rcases h.2 with h|h
    · exact h.le.trans (by decide)
    · exact h.1.le
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,h.2.1⟩)))

private theorem step34 {r : A→Bit} {t : A} (s : Step r t)
    (hw : weight r=34) (hk : 10≤affineRank r) : s.j=1 ∨ s.j=2 := by
  have hS := s.size
  have hR := s.rank
  have hP := s.positive
  have hV := s.self
  have h₁ := s.one
  have h₂ := s.two
  have h₃ := s.three
  by_cases hh : weight s.q<32
  · have H := small_stats s.q s.orth hh
    have he : s.j=2 ∨ s.j=9 ∧ s.v=4 := by omega
    rcases he with he|he
    · exact Or.inr he
    · exact (no_nine_centers s hw he.1 he.2).elim
  · exact Or.inl (by omega)

theorem rank34 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=34) :
    affineRank r≤9 := by
  by_cases hk : affineRank r≤9
  · exact hk
  exfalso
  have hK : 10≤affineRank r := by omega
  have hMax : ∀ t≠(0:A),pairEnds r t≤4 := by
    intro t ht
    by_cases hp : 0<pairEnds r t
    · obtain ⟨s⟩ := along_positive r ho t ht hp
      have H := step34 s hw hK
      have hp := s.pairs
      omega
    · omega
  have hOne : ∀ t≠(0:A),0<pairEnds r t → pairEnds r t=2 := by
    intro t ht hp
    obtain ⟨s⟩ := along_positive r ho t ht hp
    rcases step34 s hw hK with h|h
    · have h' := s.pairs; omega
    · have h' := s.size
      have hW : weight s.q=30 := by omega
      have H := short s.q s.orth (by omega) (by omega)
      rcases H with H|H|H|H
      · omega
      · omega
      · omega
      obtain ⟨z,hz,hzp⟩ := H.2.2
      have h := s.lift 4 hMax z hz
      omega
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
  have hP := s.positive
  have hE := s.pairs
  have hp := hOne t ht (by omega)
  have hV := s.self
  have hR := s.rank
  have hS := s.size
  apply ThirtyTwoMaskRank.no_small_multiplicity s.q s.orth (by omega) (by omega)
  exact s.lift 2 (fun x hx=>by_cases (fun h : 0<pairEnds r x=>by rw [hOne x hx h])
    (fun h=>by omega))

private theorem step36 {r : A→Bit} {t : A} (s : Step r t)
    (hw : weight r=36) (hk : 11≤affineRank r) : s.j=2 := by
  have hS := s.size
  have hR := s.rank
  have hP := s.positive
  have hV := s.self
  have h₁ := s.one
  have h₂ := s.two
  have h₃ := s.three
  by_cases hh : weight s.q<32
  · have H := small_stats s.q s.orth hh
    have he : s.j=10 ∧ s.v=5 := by omega
    exact (no_ten_centers s he.1 he.2).elim
  · by_cases hq : weight s.q=34
    · have H := rank34 s.q s.orth hq
      omega
    · omega

theorem rank36 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=36) :
    affineRank r≤10 := by
  by_cases hk : affineRank r≤10
  · exact hk
  exfalso
  have hK : 11≤affineRank r := by omega
  have hMax : ∀ t≠(0:A),pairEnds r t≤4 := by
    intro t ht
    by_cases hp : 0<pairEnds r t
    · obtain ⟨s⟩ := along_positive r ho t ht hp
      have H := step36 s hw hK
      have hp := s.pairs
      omega
    · omega
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
  have h := step36 s hw hK
  have hV := s.self
  have h₁ := s.one
  have hR := s.rank
  have hS := s.size
  obtain ⟨z,p,hj,_⟩ := ThirtyTwoMaskRank.eight_pair_projection s.q s.orth (by omega) (by omega)
  have hz : z≠0 := by
    intro he
    have hE : pairEnds s.q z=16 := by rw [p.pairs,hj]
    rw [he] at hE
    have hW : pairEnds s.q 0=weight s.q := by
      unfold pairEnds
      congr 1
      funext x
      rw [add_zero]
      exact (by decide : ∀ b : Bit,b*b=b) _
    rw [hW] at hE
    omega
  have H := s.lift 4 hMax z hz
  have HE := p.pairs
  omega

theorem rank38 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=38) :
    affineRank r≤11 := by
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
  have hS := s.size
  have hR := s.rank
  have hP := s.positive
  have hV := s.self
  have h₁ := s.one
  have h₂ := s.two
  have h₃ := s.three
  by_cases h : weight s.q<32
  · have H := small_stats s.q s.orth h
    omega
  have he : weight s.q=32 ∨ weight s.q=34 ∨ weight s.q=36 := by omega
  rcases he with he|he|he
  · have H := ThirtyTwoMaskRank.rank_le_nine s.q s.orth he
    omega
  · have H := rank34 s.q s.orth he
    omega
  · have H := rank36 s.q s.orth he
    omega

#print axioms rank34
#print axioms rank36
#print axioms rank38
end Zaremsky.ShortMaskSharp
