import ZaremskyPolarPhase
import ZaremskyPolarPhysical

namespace Zaremsky.StrongSquare
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.PolarCoordinates Zaremsky.PolarPhase Zaremsky.WeightedBent
open Zaremsky.ResidualSamples Zaremsky.WalshNorm

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section

theorem coeff_nonneg (F : Word → Int) (hpos : ∀ x∈labels,0≤walsh F x) (x : V) :
    0≤coeff F x := by
  unfold coeff
  exact div_nonneg (by exact_mod_cast hpos _ (frequency x).property) (by norm_num)

theorem coeff_mass (F : Word → Int) (h0 : F FlatRemoval.origin=6) : ∑ x, coeff F x=6 := by
  have h := spectral_transform F (0:V)
  have hp (x : V) : pairing x 0=1 := by
    unfold pairing
    rw [encode_zero,FlatRemoval.chi_origin]
    norm_num
  unfold WeightedBent.transform at h
  simp only [hp,mul_one,encode_zero,h0,Int.reduceNatCast] at h
  exact_mod_cast h

private theorem sEquiv (f : Label → ℚ) :
    (∑ x : V, f (frequency x))=∑ y : Label, f y :=
  Fintype.sum_equiv spectralEquiv (fun x : V => f (frequency x)) f (fun _ => rfl)

theorem coeff_square (F : Word → Int) :
    (∑ x, coeff F x^2)=((∑ x : Label, walsh F x.val^2 : Int):ℚ)/(16384:ℚ)^2 := by
  calc
    _ = ∑ x : V, ((walsh F (frequency x).val:ℚ)/16384)^2 := rfl
    _ = ∑ a : Label, ((walsh F a.val:ℚ)/16384)^2 :=
      sEquiv (fun a : Label => ((walsh F a.val:ℚ)/16384)^2)
    _ = _ := by
      simp only [div_pow]
      simp only [div_eq_mul_inv,← Finset.sum_mul,Int.cast_sum,Int.cast_pow]

theorem coeff_norm (F : Word → Int) :
    (∑ x, |coeff F x|)=(rawNorm F:ℚ)/16384 := by
  calc
    _ = ∑ x : V, |(walsh F (frequency x).val:ℚ)/16384| := rfl
    _ = ∑ a : Label, |(walsh F a.val:ℚ)/16384| :=
      sEquiv (fun a : Label => |(walsh F a.val:ℚ)/16384|)
    _ = _ := by
      unfold rawNorm
      simp only [div_eq_mul_inv,abs_mul,show |(16384:ℚ)⁻¹|=(16384:ℚ)⁻¹ by norm_num,
        ← Finset.sum_mul,Int.cast_sum,Int.cast_abs]

theorem coeff_excess (F G : Word → Int) :
    (∑ x, positivePart (|coeff G x|-coeff F x)) =
      ((∑ a : Label, max (|walsh G a.val|-walsh F a.val) 0 : Int):ℚ)/16384 := by
  calc
    _ = ∑ a : Label, positivePart (|(walsh G a.val:ℚ)/16384|-(walsh F a.val:ℚ)/16384) :=
      sEquiv (fun a => positivePart (|(walsh G a.val:ℚ)/16384|-(walsh F a.val:ℚ)/16384))
    _ = _ := by
      have h (a : Label) :
          positivePart (|(walsh G a.val:ℚ)/16384|-(walsh F a.val:ℚ)/16384) =
          (max (|walsh G a.val|-walsh F a.val) 0 : Int)/ (16384:ℚ) := by
        unfold positivePart
        have absDiv (z : ℚ) : |z/16384|=|z|/16384 := by
          simp only [div_eq_mul_inv,abs_mul,show |(16384:ℚ)⁻¹|=(16384:ℚ)⁻¹ by norm_num]
        rw [absDiv,← sub_div,← Int.cast_abs,← Int.cast_sub]
        let d := |walsh G a.val|-walsh F a.val
        change max ((d:ℚ)/16384) 0=(max d 0 : Int)/ (16384:ℚ)
        by_cases h : 0≤d
        · rw [max_eq_left h,max_eq_left (div_nonneg (by exact_mod_cast h) (by norm_num))]
        · have hh : d≤0 := le_of_not_ge h
          rw [max_eq_right hh,max_eq_right (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hh)
            (by norm_num)),Int.cast_zero,zero_div]
      simp only [h]
      simp only [div_eq_mul_inv,← Finset.sum_mul,Int.cast_sum]

/-- The stronger bound for the original capped positive spectrum. -/
theorem original_square (F : Word → Int)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (hpos : ∀ x∈labels,0≤walsh F x) :
    (200:ℚ)/256 < ∑ x, coeff F x^2 := by
  let a := coeff F
  let p₀ := p 0 (0 : V →+ Bit)
  have hC := correlation_sq p₀ pairing (e 0) a (e_sq 0) (p_sq 0 _) (p_add 0 _) pairing_mul
  change correlation p₀ a ^ 2 ≤ (∑ x, |coeff F x|) *
    (∑ y, ∑ z, |coeff F y| * |coeff F z| * |WeightedBent.transform pairing (fun x => |coeff F x|) (y+z)|) at hC
  simp only [abs_of_nonneg (coeff_nonneg F hpos _),coeff_mass F h0] at hC
  have hb := PolarPhysical.original_base_bound F h0 hpar hcap hpos
  change (∑ x, ∑ y, coeff F x*coeff F y*
      |WeightedBent.transform pairing (coeff F) (x+y)|)≤36*161/48 at hb
  have hX : |correlation p₀ a|<27 := by
    rw [← sq_abs] at hC
    change |correlation p₀ a|^2 ≤ 6*(∑ x,∑ y, coeff F x*coeff F y*
      |WeightedBent.transform pairing (coeff F) (x+y)|) at hC
    by_contra! hn
    have h := mul_nonneg (show 0≤|correlation p₀ a|-27 by linarith)
      (show 0≤|correlation p₀ a|+27 by linarith)
    nlinarith only [hC,hb,h]
  have hsq := exact_square_lower F 0 (0 : V →+ Bit) (fun x => by
    simp only [AddMonoidHom.zero_apply,add_zero]
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (hpar _ (encode x).property))
  change (127-|correlation p₀ a|)/128≤∑ x, coeff F x^2 at hsq
  linarith

/-- Excludes the high-weight denominator-sixteen branch. In the remaining
low-weight branch one still needs the binary mask classification. -/
theorem sixteen_high_weight_impossible (F : Word → Int) (n : Label → Nat)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (hpos : ∀ x∈labels,0≤walsh F x)
    (hn : ∑ i, n i=96) (hm : (∑ i,n i/2)≤16)
    (hWalsh : ∀ a : Label, walsh F a.val=1024*(n a:Int)) : False := by
  rcases RoundedSpectrum.sixteen_round F n hn hm hWalsh hpar with h | ⟨G,c,L,hParity,hSq,hNorm,hE⟩
  · have hsq := original_square F h0 hpar hcap hpos
    rw [coeff_square] at hsq
    simp only [hWalsh,mul_pow,← Finset.mul_sum,Int.cast_mul,Int.cast_pow,Int.reduceNatCast] at hsq
    have he : (∑ a : Label, (n a:Int)^2 : Int) ≤ 200 := h
    have hh : ((∑ a : Label, (n a:Int)^2 : Int):ℚ)≤200 := by exact_mod_cast he
    simp only [Int.cast_sum,Int.cast_pow,Int.cast_natCast] at hh
    norm_num at hsq
    linarith only [hsq,hh]
  · have hMass := coeff_mass F h0
    have hBase := PolarPhysical.original_base_bound F h0 hpar hcap hpos
    have hD : ∑ x, |coeff G x|≤6 := by
      rw [coeff_norm]
      have hh : (rawNorm G:ℚ)≤1024*96 := by exact_mod_cast hNorm
      linarith
    have hE' : ∑ x, positivePart (|coeff G x|-coeff F x)≤1/8 := by
      rw [coeff_excess]
      have hh : ((∑ a : Label, max (|walsh G a.val|-walsh F a.val) 0 : Int):ℚ)≤1024*2 := by
        exact_mod_cast hE
      linarith
    have hC := rounded_correlation_bound (p c L) pairing (e c) (coeff G) (coeff F)
      (e_sq c) (p_sq _ _) (p_add _ _) pairing_mul pairing_abs (coeff_nonneg F hpos) hMass hD hE' hBase
    have hL := exact_square_lower G c L hParity
    rw [coeff_square] at hL
    have hSq' : (((∑ a : Label, walsh G a.val^2):Int):ℚ)≤1024^2*192 := by exact_mod_cast hSq
    norm_num at hL hSq'
    linarith


#print axioms original_square
#print axioms sixteen_high_weight_impossible
end
end Zaremsky.StrongSquare
