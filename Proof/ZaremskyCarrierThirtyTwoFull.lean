import ZaremskyFullCarrierPeriod

namespace Zaremsky.CarrierThirtyTwoFull
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.MaskChart Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.WalshNorm Zaremsky.ResidualSamples Zaremsky.TwoFlatObstruction

variable {F : Word→Int}

noncomputable section

/-- A period up to sign of the full signed carrier is a test which
annihilates the carrier directions. -/
private theorem probe_of_period (C : Chart F (8*64) 64 2) (t : Label)
    (b : Bool) (h : ∀ x∈labels,J C (xorWord x t.val)=sgn b*J C x) :
    probe (flat C) t.val=0 := by
  have hc (a : Label) (ha : a∈points (flat C)) : χ a.val t.val=sgn b := by
    have H := walsh_translate (J C) t.val a.val t.property a.property
    have he : walsh (fun x => J C (xorWord x t.val)) a.val=
        walsh (fun x => sgn b*J C x) a.val := by
      simp only [walsh_sum]
      exact Finset.sum_congr rfl (fun l _ => by rw [h _ l.property])
    rw [he,scale] at H
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp ha
    have hsp : P C a.val=phase (C.q p) := by
      change point (flat C) p=a at hp
      rw [←hp,P_at]
    -- 512 is definitionally 8*64, fixing the scale parameter here.
    have hraw : walsh (J C) a.val= -(16384*64)*P C a.val := rawJ (j:=64) C a
    rw [hraw,hsp] at H
    rcases QuarterTrade.phase_sign (C.q p) with he|he <;> rw [he] at H <;> linarith
  ext p
  have hmem₁ : point (flat C) p∈points (flat C) := Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩
  have hmem₀ : point (flat C) 0∈points (flat C) := Finset.mem_map.mpr ⟨0,Finset.mem_univ _,rfl⟩
  have h₁ := hc (point (flat C) p) hmem₁
  have h₀ := hc (point (flat C) 0) hmem₀
  rw [point_eq,map_zero,add_zero] at h₀
  -- Express the character at a translated point as the product.
  have hsign : χ (point (flat C) p).val t.val =
      χ (encode C.b).val t.val * χ (encode (C.incl p)).val t.val := by
    rw [point_eq,encode_add,chi_xorWord _ _ _
      ((mem_words_length (encode C.b).property).trans (mem_words_length (encode (C.incl p)).property).symm)]
  rw [hsign,h₀] at h₁
  have ht : χ (encode (C.incl p)).val t.val=1 := by cases b <;> simp [sgn] at h₁ <;> omega
  have hb (b : Bool) : sgn b=1 → toBit b=0 := by revert b; decide
  have hp := hb (dot t.val (encode (C.incl p)).val) (by exact (chi_symm _ _).trans ht)
  exact hp

private theorem physical_energy (C : Chart F (8*64) 64 2) :
    ∑ a : Label,(physical (flat C) a.val)^2 = 256 := by
  classical
  have hc : (points (flat C)).card=256 := by
    simp only [points,Finset.card_map,Finset.card_univ,C.card]
    decide
  have he (a : Label) : walsh (physical (flat C)) a.val =
      if a∈points (flat C) then 128 else 0 := by
    apply raw_indicator
    rw [C.card]
    decide
  have H := raw_parseval (physical (flat C))
  change ((labels.map _).sum)=16384*((labels.map _).sum) at H
  rw [←sum_labels,←sum_labels] at H
  have hP (a : Label) : walsh (physical (flat C)) a.val*walsh (physical (flat C)) a.val =
      if a∈points (flat C) then 16384 else 0 := by
    rw [he]
    split <;> decide
  simp only [hP,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    Finset.filter_mem_eq_inter,Finset.univ_inter,hc,←pow_two] at H
  omega

/-- The full rank-eight carrier at the denominator-32 boundary is
excluded without any classification of the lower-rank removable flats. -/
theorem impossible (C : Chart F (8*64) 64 2) (hq : QuadraticPolar.hasPolar C.q)
    (hb : GeneralCarrierSpectrum.bias C=16)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a) : False := by
  classical
  have hE := support_energy C hq
  rw [hb] at hE
  generalize hm : (support C).card = m at hE
  norm_num at hE
  have hc : (support C).card=16384 := by omega
  have hAll : support C=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hc,Finset.card_univ,TailProjection.nat_card_label]
  have hj (a : Label) : J C a.val=1024 ∨ J C a.val= -1024 := by
    have hh := walsh_square C hq a
    rw [hAll,ite_eq_left (Finset.mem_univ a),hb] at hh
    have he : (walsh (P C) a.val-16)*(walsh (P C) a.val+16)=0 := by linear_combination hh
    have he' := mul_eq_zero.mp he
    change -(64:Int)*walsh (P C) a.val=1024 ∨ -(64:Int)*walsh (P C) a.val= -1024
    omega
  have hl : L C FlatRemoval.origin=9216 := by
    rw [L0 C h0,hb]
    decide
  have hp := positive (j:=64) C (by decide) (by decide) hpos
  have hNorm := norm (j:=64) C (by decide) (by decide) h0 hp
  rw [hb] at hNorm
  have hNorm' : rawNorm (G C)≤102400 := by omega
  have hg (a : Label) : -2≤G C a.val ∧ G C a.val≤2 := by
    have H := pd_bound_at_diagonal (L C) hp _ a.property
    change -L C FlatRemoval.origin≤L C a.val ∧ L C a.val≤L C FlatRemoval.origin at H
    rw [hl] at H
    have H' := decomp C a.val
    have h := hj a
    omega
  have hperiod (t : Label) (he : w t.val%2=0) (hv : G C t.val=2 ∨ G C t.val= -2) :
      probe (flat C) t.val=0 := by
    by_cases hh : t.val=FlatRemoval.origin
    · rw [hh]
      have ho := physical_origin (flat C)
      unfold physical at ho
      by_cases h : probe (flat C) FlatRemoval.origin=0
      · exact h
      · rw [ite_eq_right h] at ho; omega
    obtain ⟨b,hb⟩ := FullCarrierPeriod.period (G C) (L C) (J C) hl hp
      (fun a _ => decomp C a) (parity C hpar) hj t hh he hv
    exact probe_of_period C t b hb
  have hpoint (a : Label) :
      parityPhase a.val*(G C a.val)^2≤
        (physical (flat C) a.val)^2-qbit (bits a.val) := by
    rw [parityPhase_as_qbit]
    have hv : qbit (bits a.val)=0 ∨ qbit (bits a.val)=1 := by unfold qbit; split <;> simp
    have he := parity C hpar a.val a.property
    have Hb := hg a
    have hn := sq_nonneg (physical (flat C) a.val)
    rcases hv with h|h
    · have hw : w a.val%2=0 := (w_mod_eq_qbit a.val).trans h
      rw [h]
      have H : G C a.val=0 ∨ G C a.val=2 ∨ G C a.val= -2 := by omega
      rcases H with H|H|H
      · rw [H]; norm_num; exact hn
      · have H' := hperiod a hw (Or.inl H)
        simp only [H,physical,H',ite_true]
        rcases chi_cases a.val (flat C).center.val with z|z <;> rw [z] <;> decide
      · have H' := hperiod a hw (Or.inr H)
        simp only [H,physical,H',ite_true]
        rcases chi_cases a.val (flat C).center.val with z|z <;> rw [z] <;> decide
    · have hw : w a.val%2=1 := (w_mod_eq_qbit a.val).trans h
      rw [h]
      have H : G C a.val=1 ∨ G C a.val= -1 := by omega
      rcases H with H|H <;> rw [H] <;> norm_num <;> linarith only [hn]
  have hU := Finset.sum_le_sum (s:=(Finset.univ : Finset Label)) (fun a _ => hpoint a)
  simp only [Finset.sum_sub_distrib,physical_energy C] at hU
  have hOdd : (8128:Int)≤∑ a : Label,qbit (bits a.val) := by
    rw [sum_labels (fun a => qbit (bits a))]
    exact odd_count_at_least_8128
  have hU' : (∑ a : Label,parityPhase a.val*(G C a.val)^2)≤ -7872 := by omega
  have hL := BentCorrection.signed_bent_energy (G C)
  change -(128*(rawNorm (G C))^2)≤_ at hL
  have h := mul_nonneg (sub_nonneg.mpr hNorm') (show 0≤102400+rawNorm (G C) by
    have := norm_nonneg (G C); omega)
  nlinarith only [hL,hU',h]

#print axioms impossible
end
end Zaremsky.CarrierThirtyTwoFull
