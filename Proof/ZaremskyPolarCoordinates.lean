import ZaremskyQuadraticEnergy

namespace Zaremsky.PolarCoordinates
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.ResidualSamples Zaremsky.WeightedBent

set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section

def frequency (v : V) : Label :=
  ⟨polarFrequency (encode v).val,polarFrequency_mem _ (encode v).property⟩

def pairing (v w : V) : ℚ := χ (frequency v).val (encode w).val

theorem ambient : Fintype.card V=16384 := by
  rw [← Nat.card_eq_fintype_card]
  exact AffineFibers.ambient_card

private theorem length_eq (v w : V) : (encode v).val.length=(encode w).val.length :=
  (mem_words_length (encode v).property).trans (mem_words_length (encode w).property).symm

theorem pairing_abs (v w : V) : |pairing v w|=1 := by
  unfold pairing
  rw [← Int.cast_abs]
  rcases chi_cases (frequency v).val (encode w).val with h|h <;> norm_num [h]

theorem pairing_sq (v w : V) : pairing v w^2=1 := by
  have h := pairing_abs v w
  have he : |pairing v w|^2=1 := by rw [h,one_pow]
  rwa [sq_abs] at he

theorem pairing_sym (v w : V) : pairing v w=pairing w v := by
  unfold pairing frequency
  rw [polarFrequency_sign _ _ (length_eq w v),polarFrequency_sign _ _ (length_eq v w)]
  unfold polarValue
  have hd : dot (encode w).val (encode v).val=dot (encode v).val (encode w).val := by
    apply (show Function.Injective sgn by decide)
    exact chi_symm _ _
  rw [hd,mul_comm ((bits (encode w).val%2:Nat):Int)]

theorem pairing_mul (v w t : V) : pairing v w*pairing v t=pairing v (w+t) := by
  unfold pairing
  rw [encode_add]
  rw [chi_symm (frequency v).val (xorWord (encode w).val (encode t).val),chi_xorWord _ _ _ (length_eq w t)]
  simp only [Int.cast_mul]
  rw [chi_symm (encode w).val,chi_symm (encode t).val]

private theorem bits_zero (w : Word) (h : bits w=0) : w=List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons a s ih =>
    cases a
    · have hz : bits s=0 := by simpa [bits] using h
      simp [List.replicate_succ,← ih hz]
    · simp [bits] at h

theorem pairing_orthogonal (v : V) :
    (∑ w, pairing v w)=if v=0 then (Fintype.card V:ℚ) else 0 := by
  classical
  by_cases h : v=0
  · rw [if_pos h]
    have he (w : V) : pairing v w=1 := by
      subst v
      change (χ (polarFrequency (encode 0).val) (encode w).val : ℚ)=1
      rw [encode_zero,chi_symm]
      change (χ (encode w).val FlatRemoval.origin:ℚ)=1
      rw [FlatRemoval.chi_origin]
      norm_num
    simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  · have hv : 0<bits (encode v).val := by
      apply Classical.byContradiction
      intro hn
      have hh := bits_zero (encode v).val (by omega)
      rw [mem_words_length (encode v).property] at hh
      change (encode v).val=FlatRemoval.origin at hh
      rw [← encode_zero] at hh
      exact h (encode_inj (Subtype.ext hh))
    have hp : 0<bits (frequency v).val := polarFrequency_nonzero _ (encode v).property hv
    have hh := nontrivial_character_sum (frequency v).val (frequency v).property hp
    change ((labels.map (χ (frequency v).val)).sum)=0 at hh
    rw [← sum_labels] at hh
    have hsum : (∑ w : V, χ (frequency v).val (encode w).val)=0 :=
      (Fintype.sum_equiv QuadraticMaskSpectrum.wordEquiv
        (fun w : V => χ (frequency v).val (encode w).val)
        (fun a : Label => χ (frequency v).val a.val) (fun _ => rfl)).trans hh
    rw [if_neg h]
    unfold pairing
    rw [← Int.cast_sum,hsum]
    norm_num

theorem frequency_bijective : Function.Bijective frequency := by
  classical
  have hI : Function.Injective frequency := by
    intro v w he
    by_contra! h
    have ht : v+w≠0 := by
      intro hz
      have hh : v=w := by
        calc v=v+(w+w) := by rw [CubicNormalForm.binary_add_self,add_zero]
             _=w := by rw [← add_assoc,hz,zero_add]
      exact h hh
    have hE (x : V) : pairing v x=pairing w x := by unfold pairing; rw [he]
    have hOne (x : V) : pairing (v+w) x=1 := by
      rw [pairing_sym,pairing_mul (v:=x) (w:=v) (t:=w) |>.symm,pairing_sym x v,pairing_sym x w,← hE,← pow_two,pairing_sq]
    have hs := pairing_orthogonal (v+w)
    rw [if_neg ht] at hs
    simp only [hOne,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ambient,mul_one] at hs
    norm_num at hs
  refine (Fintype.bijective_iff_injective_and_card frequency).mpr ⟨hI,?_⟩
  exact Fintype.card_congr QuadraticMaskSpectrum.wordEquiv

def spectralEquiv : V ≃ Label := Equiv.ofBijective frequency frequency_bijective

def coeff (f : Word → Int) (v : V) : ℚ := (walsh f (frequency v).val : ℚ)/16384

theorem spectral_transform (f : Word → Int) (v : V) :
    transform pairing (coeff f) v=(f (encode v).val:ℚ) := by
  have hs := walsh_involution f (encode v).val (encode v).property
  change (labels.map (fun a => walsh f a*χ (encode v).val a)).sum=16384*f (encode v).val at hs
  rw [← sum_labels] at hs
  have hsum : (∑ x : V, walsh f (frequency x).val*χ (frequency x).val (encode v).val) =
      16384*f (encode v).val := by
    simp_rw [chi_symm _ (encode v).val]
    exact (Fintype.sum_equiv spectralEquiv
      (fun x : V => walsh f (frequency x).val*χ (encode v).val (frequency x).val)
      (fun a : Label => walsh f a.val*χ (encode v).val a.val) (fun _ => rfl)).trans hs
  have h := congrArg (fun x : Int => (x:ℚ)) hsum
  simp only [Int.cast_sum,Int.cast_mul,Int.reduceNatCast] at h
  unfold WeightedBent.transform coeff pairing
  have hh (x : V) :
      (walsh f (frequency x).val:ℚ)/16384*(χ (frequency x).val (encode v).val:ℚ) =
      ((walsh f (frequency x).val:ℚ)*(χ (frequency x).val (encode v).val:ℚ))/16384 := by ring
  simp only [hh]
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [h]
  ring

#print axioms spectral_transform
end
end Zaremsky.PolarCoordinates
