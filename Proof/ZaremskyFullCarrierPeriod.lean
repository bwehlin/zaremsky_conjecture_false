import ZaremskyExcludeSevenSix

namespace Zaremsky.FullCarrierPeriod
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples
open Zaremsky.QuadraticMaskSpectrum Zaremsky.MaskCorrection Zaremsky.TailProjection

private theorem bits_pos (x : Label) (h : x.val ≠ FlatRemoval.origin) : 0 < bits x.val := by
  have hZ (t : Word) (hz : bits t = 0) : t = List.replicate t.length false := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      cases a
      · have h : bits t = 0 := by simpa [bits] using hz
        simp [List.replicate_succ,← ih h]
      · simp [bits] at hz
  by_cases hn : bits x.val = 0
  · exact False.elim (h ((hZ _ hn).trans (by rw [mem_words_length x.property]; rfl)))
  · omega

private noncomputable def half (t : Label) : Finset Label :=
  Finset.univ.filter (fun x => polarValue x.val t.val = 1)

private theorem half_card (t : Label) (ht : 0 < bits t.val) : (half t).card = 8192 := by
  have hu := polarFrequency_mem t.val t.property
  have hn := polarFrequency_nonzero t.val t.property ht
  have h := nontrivial_character_sum _ hu hn
  change (labels.map (χ (polarFrequency t.val))).sum = 0 at h
  rw [← sum_labels (χ (polarFrequency t.val))] at h
  have he (x : Label) : χ (polarFrequency t.val) x.val =
      1-2*(if polarValue x.val t.val = 1 then 1 else 0) := by
    rw [polarFrequency_sign _ _ ((mem_words_length x.property).trans (mem_words_length t.property).symm)]
    unfold polarValue
    split <;> omega
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,nat_card_label] at h
  change (16384:Int)-2*((half t).card:Int)=0 at h
  omega

private theorem polar_sum_zero (t x y : Label)
    (hx : polarValue x.val t.val = 1) (hy : polarValue y.val t.val = 1) :
    polarValue (xorEquiv y x).val t.val = 0 := by
  have H (a : Label) : χ (polarFrequency t.val) a.val = 1-2*polarValue a.val t.val :=
    polarFrequency_sign _ _ ((mem_words_length a.property).trans (mem_words_length t.property).symm)
  have he : χ (polarFrequency t.val) (xorEquiv y x).val =
      χ (polarFrequency t.val) x.val * χ (polarFrequency t.val) y.val := by
    change χ (polarFrequency t.val) (xorWord x.val y.val) = _
    rw [chi_symm _ (xorWord x.val y.val),
      chi_xorWord _ _ _ ((mem_words_length x.property).trans (mem_words_length y.property).symm),
      chi_symm x.val _, chi_symm y.val _]
  rw [H _,H x,H y,hx,hy] at he
  omega

private theorem diff_parity (G : Word → Int) (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (t x : Label) (he : w t.val % 2 = 0) (b : Bool) :
    (G x.val - sgn b * G (xorEquiv t x).val) % 2 = polarValue x.val t.val := by
  have h := parity_polar_formula x.val t.val ((mem_words_length x.property).trans (mem_words_length t.property).symm)
  rw [he] at h
  have h0 := hpar x.val x.property
  have h1 := hpar (xorEquiv t x).val (xorEquiv t x).property
  change G (xorWord x.val t.val) % 2 = w (xorWord x.val t.val) % 2 at h1
  change (G x.val-sgn b*G (xorWord x.val t.val))%2 = _
  let z := (((dot x.val t.val).toNat : Int)+
      ((bits x.val % 2 : Nat):Int)*((bits t.val % 2 : Nat):Int))
  change (G x.val-sgn b*G (xorWord x.val t.val))%2 = z % 2
  have hh : w (xorWord x.val t.val) % 2 = (w x.val % 2 + z) % 2 := by
    rw [h]
    congr 1
    unfold z
    omega
  cases b <;> simp only [sgn,if_true,if_false,Bool.false_eq_true,one_mul,neg_one_mul] <;> omega

/-- At the full-support quarter-amplitude boundary, an even
magnitude-two test must make the signed correction periodic up to sign. -/
theorem period (G L J : Word→Int)
    (hL0 : L FlatRemoval.origin=9216) (hR : ∀ a∈labels,0≤walsh L a)
    (hdecomp : ∀ a∈labels,4096*G a=L a+J a)
    (hpar : ∀ a∈labels,G a%2=w a%2)
    (hJ : ∀ a : Label,J a.val=1024 ∨ J a.val= -1024)
    (t : Label) (ht0 : t.val≠FlatRemoval.origin) (hte : w t.val%2=0)
    (hval : G t.val=2 ∨ G t.val= -2) :
    ∃ b : Bool, ∀ x∈labels,J (xorWord x t.val)=sgn b*J x := by
  classical
  obtain ⟨b,hb'⟩ : ∃ b : Bool, G t.val = 2*sgn b := by
    rcases hval with h | h
    · exact ⟨false, h.trans (by decide)⟩
    · exact ⟨true, h.trans (by decide)⟩
  let P (x : Word) := L x - sgn b * L (xorWord x t.val)
  have hp (x : Word) (hx : x ∈ labels) : 0 ≤ walsh P x := by
    have h := hR x hx
    cases b
    · have h' : P = fun x => L x - L (xorWord x t.val) := by funext x; simp [P,sgn]
      rw [h',walsh_translate_sub _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> (simp [sgn,ht]; try omega)
    · have h' : P = fun x => L x + L (xorWord x t.val) := by
        funext x; simp [P,sgn,sub_eq_add_neg]
      rw [h',walsh_translate_add _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> (simp [sgn,ht]; try omega)
  have hP0 : P FlatRemoval.origin≤2048 := by
    have hz := xor_zero_left t.val 14 (mem_words_length t.property)
    change xorWord FlatRemoval.origin t.val=t.val at hz
    have h := hdecomp t.val t.property
    rw [hb'] at h
    have hj := hJ t
    change L FlatRemoval.origin-sgn b*L (xorWord FlatRemoval.origin t.val)≤2048
    rw [hz,hL0]
    cases b <;> simp [sgn] at h ⊢ <;> omega
  have hbound (x : Label) : -2048≤P x.val ∧ P x.val≤2048 := by
    have h := pd_bound_at_diagonal P hp x.val x.property
    change -P FlatRemoval.origin≤P x.val ∧ P x.val≤P FlatRemoval.origin at h
    omega
  have hsat (x : Label) (hx : polarValue x.val t.val=1) :
      P x.val=2048 ∨ P x.val= -2048 := by
    let y := xorEquiv t x
    have hd := diff_parity G hpar t x hte b
    rw [hx] at hd
    have h₁ := hdecomp x.val x.property
    have h₂ := hdecomp y.val y.property
    have hJ₁ := hJ x
    have hJ₂ := hJ y
    have hb := hbound x
    change -2048≤L x.val-sgn b*L y.val ∧ L x.val-sgn b*L y.val≤2048 at hb
    change (G x.val-sgn b*G y.val)%2=1 at hd
    change L x.val-sgn b*L y.val=2048 ∨ L x.val-sgn b*L y.val= -2048
    cases b <;> simp [sgn] at hb hd ⊢ <;> omega
  have hc := half_card t (bits_pos t ht0)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(half t).card by omega)
  have hx1 := (Finset.mem_filter.mp hx).2
  have h0 : P FlatRemoval.origin=2048 := by
    have h := pd_bound_at_diagonal P hp x.val x.property
    change -P FlatRemoval.origin≤P x.val ∧ P x.val≤P FlatRemoval.origin at h
    have hx := hsat x hx1
    omega
  obtain ⟨e,he⟩ : ∃ c : Bool,P x.val=sgn c*P FlatRemoval.origin := by
    rw [h0]
    rcases hsat x hx1 with h|h
    · exact ⟨false,h.trans (by decide)⟩
    · exact ⟨true,h.trans (by decide)⟩
  have hall (a : Label) : P a.val=2048 ∨ P a.val= -2048 := by
    have hbit : polarValue a.val t.val=0 ∨ polarValue a.val t.val=1 := by unfold polarValue; omega
    rcases hbit with h|h
    · let v := xorEquiv x a
      have H (a : Label) : χ (polarFrequency t.val) a.val=1-2*polarValue a.val t.val :=
        polarFrequency_sign _ _ ((mem_words_length a.property).trans (mem_words_length t.property).symm)
      have hχ : χ (polarFrequency t.val) v.val =
          χ (polarFrequency t.val) a.val*χ (polarFrequency t.val) x.val := by
        change χ (polarFrequency t.val) (xorWord a.val x.val)=_
        rw [chi_symm _ (xorWord a.val x.val),
          chi_xorWord _ _ _ ((mem_words_length a.property).trans (mem_words_length x.property).symm),
          chi_symm a.val _,chi_symm x.val _]
      rw [H v,H a,H x,h,hx1] at hχ
      have hv : polarValue v.val t.val=1 := by omega
      have hs := hsat v hv
      have ht := pd_saturated_translate P hp x.val x.property e he a.val a.property
      change P v.val=sgn e*P a.val at ht
      cases e <;> simp [sgn] at ht <;> omega
    · exact hsat a h
  refine ⟨!b,?_⟩
  intro a ha
  let x : Label := ⟨a,ha⟩
  let y := xorEquiv t x
  have h₁ := hdecomp x.val x.property
  have h₂ := hdecomp y.val y.property
  have hJ₁ := hJ x
  have hJ₂ := hJ y
  have hb := hall x
  change L x.val-sgn b*L y.val=2048 ∨ L x.val-sgn b*L y.val= -2048 at hb
  change J y.val=sgn (!b)*J x.val
  cases b <;> simp [sgn] at hb ⊢ <;> omega

#print axioms period
end Zaremsky.FullCarrierPeriod
