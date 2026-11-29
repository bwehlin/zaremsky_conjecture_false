import ZaremskyPolarCoordinates

namespace Zaremsky.PolarPhase
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.PolarCoordinates
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
noncomputable section

def p (c : Bit) (L : V →+ Bit) (v : V) : ℚ := phase ((w (encode v).val:Bit)+c+L v)
def e (c : Bit) : ℚ := phase c

private theorem phase_add (a b : Bit) : phase (a+b)=phase a*phase b := by revert a b; decide
private theorem phase_sq (a : Bit) : (phase a:ℚ)^2=1 := by revert a; decide

theorem p_sq (c : Bit) (L : V →+ Bit) (v : V) : p c L v^2=1 := phase_sq _
theorem e_sq (c : Bit) : e c^2=1 := phase_sq _

theorem pairing_polar (a b : V) :
    pairing a b = (phase (polarValue (encode a).val (encode b).val:Bit):ℚ) := by
  rw [pairing_sym a b]
  change (χ (polarFrequency (encode b).val) (encode a).val:ℚ)=_
  rw [polarFrequency_sign _ _ ((mem_words_length (encode a).property).trans
      (mem_words_length (encode b).property).symm)]
  have h : polarValue (encode a).val (encode b).val=0 ∨ polarValue (encode a).val (encode b).val=1 := by
    unfold polarValue
    omega
  rcases h with h|h <;> norm_num [h,phase]

theorem p_add (c : Bit) (L : V →+ Bit) (x y : V) :
    p c L (x+y) = e c*p c L x*p c L y*pairing x y := by
  have h := parity_polar_formula (encode x).val (encode y).val
    ((mem_words_length (encode x).property).trans (mem_words_length (encode y).property).symm)
  rw [← encode_add] at h
  have h' : w (encode (x+y)).val%2 =
      (w (encode x).val+w (encode y).val+
        polarValue (encode x).val (encode y).val)%2 := by unfold polarValue; omega
  have hbit := (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr h'
  push_cast at hbit
  unfold p e
  have hh : (w (encode (x+y)).val:Bit)+c+L (x+y) =
      c+((w (encode x).val:Bit)+c+L x)+((w (encode y).val:Bit)+c+L y)+
        (polarValue (encode x).val (encode y).val:Bit) := by
    rw [hbit,map_add]
    have hB (a b c d l m : Bit) :
        (a+b+d)+c+(l+m)=c+(a+c+l)+(b+c+m)+d := by revert a b c d l m; decide
    exact hB _ _ _ _ _ _
  rw [hh,pairing_polar]
  simp only [phase_add,Int.cast_mul]

theorem odd_square (F : Word → Int) (c : Bit) (L : V →+ Bit)
    (hpar : ∀ v, (F (encode v).val:Bit)=(w (encode v).val:Bit)+c+L v)
    (v : V) (hp : p c L v = -1) :
    1≤WeightedBent.transform pairing (coeff F) v^2 := by
  change (phase ((w (encode v).val:Bit)+c+L v):ℚ)= -1 at hp
  rw [← hpar] at hp
  have hn : F (encode v).val≠0 := by
    intro h
    norm_num [h,phase] at hp
  rw [spectral_transform]
  have hh : (F (encode v).val:ℚ)≠0 := by exact_mod_cast hn
  have hs : (1:ℚ)≤|(F (encode v).val:ℚ)| := by
    rw [← Int.cast_abs]
    have hh : 1≤|F (encode v).val| := by
      rcases lt_or_gt_of_ne hn with ht|ht
      · rw [abs_of_neg ht]; omega
      · rw [abs_of_pos ht]; omega
    exact_mod_cast hh
  rw [← sq_abs]
  nlinarith only [hs,mul_nonneg (show 0≤|(F (encode v).val:ℚ)|-1 by linarith)
    (show 0≤|(F (encode v).val:ℚ)|+1 by linarith)]

theorem exact_square_lower (F : Word → Int) (c : Bit) (L : V →+ Bit)
    (hpar : ∀ v, (F (encode v).val:Bit)=(w (encode v).val:Bit)+c+L v) :
    (127-|WeightedBent.correlation (p c L) (coeff F)|)/128 ≤ ∑ x, coeff F x^2 :=
  QuadraticEnergy.square_lower pairing (p c L) (e c) (coeff F) ambient (e_sq c)
    (p_sq c L) (p_add c L) pairing_sym pairing_mul (fun x => by
      by_cases hx : x=0
      · simpa only [ite_eq_left hx] using pairing_orthogonal x
      · simpa only [ite_eq_right hx] using pairing_orthogonal x)
    CubicNormalForm.binary_add_self (odd_square F c L hpar)

#print axioms exact_square_lower
end
end Zaremsky.PolarPhase
