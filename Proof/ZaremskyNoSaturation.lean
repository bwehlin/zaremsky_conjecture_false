import ZaremskyEighthEqualPairs

namespace Zaremsky.NoSaturation
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer Zaremsky.AffineBaseline

theorem origin_only (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hP : ∀ a∈labels,F a%2=w a%2) (hpos : ∀ a∈labels,0≤walsh F a) (t : V)
    (hV : F (encode t).val=6 ∨ F (encode t).val= -6) : t=0 := by
  by_cases ht : t=0
  · exact ht
  exfalso
  let x := encode t
  have hx : x.val≠FlatRemoval.origin := by
    intro h
    exact ht (encode_inj (Subtype.ext (h.trans encode_zero.symm)))
  obtain ⟨b,hb⟩ : ∃ b : Bool,F x.val=sgn b*F FlatRemoval.origin := by
    change F x.val=6 ∨ F x.val= -6 at hV
    rcases hV with h|h
    · exact ⟨false,by rw [h,h0]; decide⟩
    · exact ⟨true,by rw [h,h0]; decide⟩
  apply bent_no_period x.val x.property (ExtendedBoundaryCorrection.bits_pos x hx)
  intro z hz
  have h := pd_saturated_translate F hpos x.val x.property b hb z hz
  have hP₁ := hP _ (xorEquiv x ⟨z,hz⟩).property
  change F (xorWord z x.val)%2=w (xorWord z x.val)%2 at hP₁
  have hP₂ := hP _ hz
  have he : w (xorWord z x.val)%2=w z%2 := by
    cases b <;> simp [sgn] at h <;> omega
  unfold parityPhase
  rw [he]

theorem weight_le_two_of_five (F : Word→Int) (x : V)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hval : F (encode x).val=5 ∨ F (encode x).val= -5) : PolarPhysical.weight x≤2 := by
  let p := PolarPhysical.weight x
  have hP : p≤15 := PolarPhysical.weight_le x
  have he : p%2=0 := by dsimp [p]; rw [PolarPhysical.weight_eq,fullWeight]; omega
  have hC := hc _ (encode x).property
  unfold w at hC
  rw [←PolarPhysical.weight_eq] at hC
  change -(max (6-(p:Int)/2) (-(6-(p:Int)/2)))≤F (encode x).val ∧
    F (encode x).val≤max (6-(p:Int)/2) (-(6-(p:Int)/2)) at hC
  change p≤2
  omega

#print axioms origin_only
end Zaremsky.NoSaturation
