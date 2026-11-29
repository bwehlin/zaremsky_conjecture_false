import ZaremskyFortyTwoMaskRank
import ZaremskyEighthAnnihilator

namespace Zaremsky.FinishMaskRanks
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.CubicSlices
open Zaremsky.MaskProjection Zaremsky.QuadraticWeight Zaremsky.ShortMaskRanks
open Zaremsky.LongMaskRanks Zaremsky.FortyTwoMaskRank
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer Zaremsky.MaskChart

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

theorem rank44 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=44) : affineRank r≤13 := by
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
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
  have he : weight s.q=40 ∨ weight s.q=42 := by omega
  rcases he with he|he
  · have H := rank40 s.q s.orth he
    omega
  · have H := rank42 s.q s.orth he
    omega

theorem rank46 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=46) : affineRank r≤14 := by
  obtain ⟨a,t,ht,ha,ht'⟩ := select_pair r (by omega)
  obtain ⟨s⟩ := along r ho t a ht ha ht'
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
  have he : weight s.q=40 ∨ weight s.q=42 ∨ weight s.q=44 := by omega
  rcases he with he|he|he
  · have H := rank40 s.q s.orth he
    omega
  · have H := rank42 s.q s.orth he
    omega
  · have H := rank44 s.q s.orth he
    omega

/-- Original denominator-eight candidates of weight 42, 44 or 46
are impossible: the physical cap lower bound exceeds the rank table. -/
theorem weight_le40 (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : weight (mask F 2048)≤40 := by
  let r := mask F 2048
  change weight r≤40
  by_cases h : weight r≤40
  · exact h
  exfalso
  have hdiv := ExcludeFour.raw_divisible_2048 F h0 hp hc hpos
  rcases EighthMask.candidate F h0 hp hc hpos with hQ|⟨hd,hmin,hmax,heven⟩
  · have hR : r=0 := by
      funext a
      change ((walsh F (encode a).val/2048 : Int):Bit)=0
      exact (ZMod.intCast_eq_intCast_iff' _ 0 2).mpr (by
        have H := hQ _ (encode a).property
        omega)
    rw [hR] at h
    have hz : weight (0:V→Bit)=0 := by simp [weight]
    omega
  have hO := mask_orthogonal F hd
  have hM := EighthMask.paired_mass F h0 hpos hdiv
  change weight r+2*EighthPhysical.residual F=48 at hM
  change weight r≤46 at hmax
  change 2∣weight r at heven
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight r by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  have HL := EighthAnnihilator.rank_lower F a ha' h0 hpos hdiv hc (by omega) (by omega)
  change 16≤affineRank r+EighthPhysical.residual F at HL
  have hS : weight r=42 ∨ weight r=44 ∨ weight r=46 := by omega
  rcases hS with hS|hS|hS
  · have H := rank42 r hO hS
    omega
  · have H := rank44 r hO hS
    omega
  · have H := rank46 r hO hS
    omega

#print axioms rank44
#print axioms rank46
#print axioms weight_le40
end Zaremsky.FinishMaskRanks
