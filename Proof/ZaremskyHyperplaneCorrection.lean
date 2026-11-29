import ZaremskyExtendedBoundaryCorrection

namespace Zaremsky.HyperplaneCorrection
open scoped BigOperators
open Zaremsky.WalshNorm Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples
open Zaremsky.QuadraticMaskSpectrum Zaremsky.MaskCorrection Zaremsky.TailProjection

theorem single_character (P : Word→Int) (s : Int) (hs : 0<s)
    (h0 : P FlatRemoval.origin=s) (hp : ∀ a∈labels,0≤walsh P a)
    (hSat : ∀ x : Label,P x.val=s ∨ P x.val= -s) :
    ∃ a : Label,∀ x : Label, P x.val=s*χ a.val x.val := by
  classical
  have hsum : (∑ a : Label,walsh P a.val)=16384*s := by
    rw [sum_labels (walsh P)]
    change S labels (walsh P)=_
    rw [total_raw_mass_diagonal]
    change 16384 * P FlatRemoval.origin=_
    rw [h0]
  obtain ⟨a,ha⟩ : ∃ a : Label,0<walsh P a.val := by
    by_contra! h
    have H := Finset.sum_nonpos (s:=(Finset.univ : Finset Label)) (fun x _=>h x)
    rw [hsum] at H
    omega
  refine ⟨a,fun x=>?_⟩
  obtain ⟨b,hb⟩ : ∃ b : Bool,P x.val=s*sgn b := by
    rcases hSat x with h|h
    · exact ⟨false,by simpa [sgn] using h⟩
    · exact ⟨true,by simpa [sgn] using h⟩
  have hwal : (∑ z : Label,walsh P z.val*χ x.val z.val)=16384*P x.val := by
    rw [sum_labels (fun z => walsh P z*χ x.val z)]
    exact walsh_involution P _ x.property
  have hpoints (z : Label) : 0 ≤ walsh P z.val*(1-sgn b*χ x.val z.val) := by
    refine mul_nonneg (hp _ z.property) ?_
    rcases chi_cases x.val z.val with h|h <;> rw [h] <;> cases b <;> decide
  have hzero : (∑ z : Label,walsh P z.val*(1-sgn b*χ x.val z.val))=0 := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,mul_left_comm _ (sgn b),←Finset.mul_sum,hsum,hwal,hb]
    cases b <;> simp [sgn]
  have hAt := (Finset.sum_eq_zero_iff_of_nonneg (fun z _=>hpoints z)).mp hzero a (Finset.mem_univ _)
  have H := (mul_eq_zero.mp hAt).resolve_left ha.ne'
  rw [chi_symm, hb]
  rcases chi_cases x.val a.val with h|h <;> rw [h] at H ⊢ <;> cases b <;> dsimp [sgn] at H ⊢ <;> omega

private theorem char_mul (x a b : Label) :
    χ x.val (xorWord a.val b.val)=χ x.val a.val*χ x.val b.val := by
  rw [chi_symm,chi_xorWord _ _ _ ((mem_words_length a.property).trans
    (mem_words_length b.property).symm),chi_symm a.val x.val,chi_symm b.val x.val]

/-- A half-amplitude correction supported on exactly one hyperplane
has a raw coefficient with magnitude equal to 2048 times its support
size whenever an even magnitude-two test is available off it. -/
theorem large_raw (G L J : Word→Int) (u : Label)
    (hL0 : L FlatRemoval.origin=10240) (hR : ∀ a∈labels,0≤walsh L a)
    (hD : ∀ a∈labels,4096*G a=L a+J a) (hpar : ∀ a∈labels,G a%2=w a%2)
    (hOff : ∀ x : Label,χ u.val x.val= -1 → J x.val=0)
    (hOn : ∀ x : Label,χ u.val x.val=1 → J x.val=2048 ∨ J x.val= -2048)
    (t : Label) (ht : χ u.val t.val= -1) (he : w t.val%2=0)
    (htwo : G t.val=2 ∨ G t.val= -2) :
    ∃ a : Label, walsh J a.val= -2048 * ((Finset.univ.filter (fun x : Label => χ u.val x.val=1)).card:Int) := by
  classical
  obtain ⟨b,hb⟩ : ∃ b : Bool,G t.val=2*sgn b := by
    rcases htwo with h|h
    · exact ⟨false,h.trans (by decide)⟩
    · exact ⟨true,h.trans (by decide)⟩
  let P (x : Word) := L x - sgn b * L (xorWord x t.val)
  have hp (x : Word) (hx : x∈labels) : 0≤walsh P x := by
    have h := hR x hx
    cases b
    · have h' : P=(fun x=>L x-L (xorWord x t.val)) := by funext x; simp [P,sgn]
      rw [h',walsh_translate_sub _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> simp [sgn]
      omega
    · have h' : P=(fun x=>L x+L (xorWord x t.val)) := by funext x; simp [P,sgn,sub_eq_add_neg]
      rw [h',walsh_translate_add _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> simp [sgn]
      omega
  have hp0 : P FlatRemoval.origin=2048 := by
    have hz : xorWord FlatRemoval.origin t.val=t.val := xor_zero_left _ 14 (mem_words_length t.property)
    have H := hD _ t.property
    unfold P
    rw [hz,hL0]
    rw [hOff t ht,add_zero,hb] at H
    cases b <;> simp [sgn] at H ⊢ <;> omega
  have hshift (x : Label) : χ u.val (xorEquiv t x).val = -χ u.val x.val := by
    change χ u.val (xorWord x.val t.val)=_
    rw [char_mul u x t,ht,mul_neg,mul_one]
  have H (x : Label) : 4096*(G x.val-sgn b*G (xorEquiv t x).val) =
      P x.val+J x.val-sgn b*J (xorEquiv t x).val := by
    change 4096*(G x.val-sgn b*G (xorEquiv t x).val) =
      L x.val-sgn b*L (xorEquiv t x).val+J x.val-sgn b*J (xorEquiv t x).val
    linear_combination hD x.val x.property - sgn b * hD _ (xorEquiv t x).property
  have hSat (x : Label) : P x.val=2048 ∨ P x.val= -2048 := by
    have hB := pd_bound_at_diagonal P hp _ x.property
    change -P FlatRemoval.origin≤P x.val ∧ P x.val≤P FlatRemoval.origin at hB
    rw [hp0] at hB
    have E := H x
    rcases chi_cases u.val x.val with hx|hx
    · have hy : χ u.val (xorEquiv t x).val= -1 := by rw [hshift,hx]
      rw [hOff _ hy,mul_zero,sub_zero] at E
      rcases hOn x hx with h|h <;> rw [h] at E <;> omega
    · have hy : χ u.val (xorEquiv t x).val=1 := by rw [hshift,hx,neg_neg]
      rw [hOff _ hx,add_zero] at E
      rcases hOn _ hy with h|h <;> rw [h] at E <;> cases b <;> simp [sgn] at E <;> omega
  obtain ⟨a,ha⟩ := single_character P 2048 (by decide) hp0 hp hSat
  let c : Label := ⟨polarFrequency t.val,polarFrequency_mem _ t.property⟩
  let d := xorEquiv c a
  have hAgree (x : Label) (hx : χ u.val x.val=1) : J x.val * χ d.val x.val= -2048 := by
    have hy : χ u.val (xorEquiv t x).val= -1 := by rw [hshift,hx]
    have hEq := H x
    rw [hOff _ hy,mul_zero,sub_zero,ha] at hEq
    have hParity := ExtendedBoundaryCorrection.diff_parity G hpar t x he b
    have hsign : χ c.val x.val=1-2*polarValue x.val t.val :=
      polarFrequency_sign _ _ ((mem_words_length x.property).trans (mem_words_length t.property).symm)
    have hd : χ d.val x.val=χ a.val x.val*χ c.val x.val := by
      change χ (xorWord a.val c.val) x.val=_
      rw [chi_symm,char_mul x a c,chi_symm x.val a.val,chi_symm x.val c.val]
    rw [hd,hsign]
    have hbit : polarValue x.val t.val=0 ∨ polarValue x.val t.val=1 := by unfold polarValue; omega
    rcases hbit with hz|hz <;> rcases chi_cases a.val x.val with hc|hc <;>
      rw [hc] at hEq ⊢ <;> rw [hz] at hParity ⊢ <;> norm_num at hEq ⊢ <;>
      rcases hOn x hx with hj|hj <;> rw [hj] at hEq ⊢ <;> norm_num at hEq ⊢ <;> omega
  refine ⟨d,?_⟩
  rw [walsh_sum]
  have h (x : Label) : J x.val*χ d.val x.val=if χ u.val x.val=1 then -2048 else 0 := by
    rcases chi_cases u.val x.val with hx|hx
    · rw [ite_eq_left hx]; exact hAgree x hx
    · rw [hOff x hx,zero_mul,ite_eq_right (by rw [hx]; decide)]
  simp only [h,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms large_raw
end Zaremsky.HyperplaneCorrection
