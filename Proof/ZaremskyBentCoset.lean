import ZaremskyQuinticEvenSupport

namespace Zaremsky.BentCoset
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples Zaremsky.TailProjection

theorem lower (P f : Word → Int)
    (hB : ∀ a∈labels, -128≤walsh P a ∧ walsh P a≤128) :
    -(128 * (∑ a : Label, |walsh f a.val|)^2) ≤
      268435456 * (∑ x : Label, P x.val * (f x.val)^2) := by
  let A := walsh f
  have hcorr := corr_expand_for P A
  have hL : (∑ x : Label, P x.val * (walsh A x.val * walsh A x.val)) =
      ∑ y : Label, ∑ z : Label, A y.val * A z.val * walsh P (xorWord y.val z.val) := by
    rw [sum_labels (fun x => P x * (walsh A x * walsh A x))]
    have hR (y : Word) : (∑ z : Label, A y * A z.val * walsh P (xorWord y z.val)) =
        S labels (fun z => A y * A z * walsh P (xorWord y z)) :=
      sum_labels (fun z => A y * A z * walsh P (xorWord y z))
    simp only [hR]
    rw [sum_labels (fun y => S labels (fun z => A y*A z*walsh P (xorWord y z)))]
    exact hcorr
  have hterm (y z : Label) :
      (-128) * (|A y.val| * |A z.val|) ≤
        A y.val * A z.val * walsh P (xorWord y.val z.val) := by
    have h := hB _ (xor_mem _ _ y.property z.property)
    have he : |walsh P (xorWord y.val z.val)|≤128 := abs_le.mpr h
    have hA : 0≤|A y.val| * |A z.val| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hh := mul_le_mul_of_nonneg_left he hA
    have hl := neg_abs_le (A y.val*A z.val*walsh P (xorWord y.val z.val))
    rw [abs_mul,abs_mul] at hl
    linarith only [hh,hl]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun y _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun z _ => hterm y z))
  rw [← hL] at h
  have hA (x : Label) : walsh A x.val = 16384 * f x.val :=
    walsh_involution f _ x.property
  simp only [hA] at h
  have hR :
      (∑ x : Label, P x.val * ((16384*f x.val)*(16384*f x.val))) =
      268435456 * (∑ x : Label, P x.val * (f x.val)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hE :
      (∑ y : Label, ∑ z : Label, (-128) * (|A y.val| * |A z.val|)) =
        -(128 * (∑ a : Label, |A a.val|)^2) := by
    have hh (y z : Label) :
        (-128 : Int) * (|A y.val| * |A z.val|) = (-128) * |A y.val| * |A z.val| := by ring
    simp only [hh, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [hR,hE] at h
  exact h

def onHalf (u : Label) (x : Word) : Int :=
  if χ u.val x = -1 then parityPhase x else 0

private theorem half_walsh (u a : Label) :
    2*walsh (onHalf u) a.val =
      walsh parityPhase a.val-walsh parityPhase (xorWord a.val u.val) := by
  have h (x : Label) : 2*(onHalf u x.val*χ a.val x.val) =
      parityPhase x.val*χ a.val x.val-parityPhase x.val*χ (xorWord a.val u.val) x.val := by
    rw [chi_xorWord _ _ _ ((mem_words_length a.property).trans (mem_words_length u.property).symm)]
    rcases chi_cases u.val x.val with h|h
    · simp [onHalf,h]
    · simp [onHalf,h]; ring
  simp only [WalshNorm.walsh_sum]
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => h x)

theorem bound (u : Label) : ∀ a∈labels,-128≤walsh (onHalf u) a ∧ walsh (onHalf u) a≤128 := by
  intro a ha
  have h := half_walsh u ⟨a,ha⟩
  have A := bent_parity a ha
  have B := bent_parity (xorWord a u.val) (xor_mem _ _ ha u.property)
  change walsh parityPhase a=128 ∨ walsh parityPhase a= -128 at A
  change walsh parityPhase (xorWord a u.val)=128 ∨ walsh parityPhase (xorWord a u.val)= -128 at B
  change 2*walsh (onHalf u) a=walsh parityPhase a-walsh parityPhase (xorWord a u.val) at h
  omega

private noncomputable def half (u : Label) : Finset Label :=
  Finset.univ.filter (fun a => χ u.val a.val= -1)

private theorem half_card (u : Label) (hu : u.val≠FlatRemoval.origin) :
    (half u).card=8192 := by
  have hn : 0<bits u.val := by
    have hz (x : Word) (h : bits x=0) : x=List.replicate x.length false := by
      induction x with
      | nil => rfl
      | cons b t ih =>
        cases b
        · have ht : bits t=0 := by simpa [bits] using h
          simp [List.replicate_succ,←ih ht]
        · simp [bits] at h
    by_contra! he
    exact hu ((hz _ (by omega)).trans (by rw [mem_words_length u.property]; rfl))
  have h := nontrivial_character_sum _ u.property hn
  change (labels.map (χ u.val)).sum=0 at h
  rw [←sum_labels] at h
  have he (a : Label) : χ u.val a.val=1-2*(if χ u.val a.val= -1 then (1:Int) else 0) := by
    rcases chi_cases u.val a.val with h|h <;> simp [h]
  rw [Finset.sum_congr rfl (fun a _ => he a)] at h
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,Finset.card_univ,nat_card_label] at h
  change (16384:Int)-2*((half u).card:Int)=0 at h
  omega

private theorem odd_count (u : Label) (hu : u.val≠FlatRemoval.origin) :
    (4032:Int)≤∑ a ∈ half u,qbit (bits a.val) := by
  have H := (bound u _ FlatRemoval.origin_mem).2
  rw [WalshNorm.walsh_sum] at H
  have hp (x : Label) : χ FlatRemoval.origin x.val=1 := by
    rw [chi_symm,FlatRemoval.chi_origin]
  simp only [hp,mul_one,onHalf,←Finset.sum_filter,parityPhase_as_qbit] at H
  change (∑ a ∈ half u,(1-2*qbit (bits a.val)))≤128 at H
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one,
    half_card u hu] at H
  omega

/-- A whole hyperplane coset misses the correction. On that coset the
positive remainder alone pays for the bent square estimate. -/
theorem even_test (G L J : Word → Int) (s : Int) (u : Label)
    (hu : u.val≠FlatRemoval.origin) (hs : 0≤s ∧ s≤4096)
    (hL0 : L FlatRemoval.origin=8192+s)
    (hR : ∀ a∈labels,0≤walsh L a)
    (hD : ∀ a∈labels,4096*G a=L a+J a)
    (hpar : ∀ a∈labels,G a%2=w a%2)
    (hOff : ∀ a : Label, χ u.val a.val= -1 → J a.val=0) :
    ∃ t : Label, χ u.val t.val= -1 ∧ w t.val%2=0 ∧ (G t.val=2 ∨ G t.val= -2) := by
  classical
  by_contra hn
  have hP (a : Label) (ha : a∈half u) :
      parityPhase a.val * (G a.val)^2 ≤ -qbit (bits a.val) := by
    have hu : χ u.val a.val= -1 := (Finset.mem_filter.mp ha).2
    have hJ := hOff a hu
    have H := hD a.val a.property
    rw [hJ,add_zero] at H
    have hl := pd_bound_at_diagonal L hR _ a.property
    change -L FlatRemoval.origin ≤ L a.val ∧ L a.val ≤ L FlatRemoval.origin at hl
    rw [hL0,←H] at hl
    have hp := hpar _ a.property
    rw [w_mod_eq_qbit] at hp
    rw [parityPhase_as_qbit]
    have hb : qbit (bits a.val)=0 ∨ qbit (bits a.val)=1 := by unfold qbit; split <;> simp
    rcases hb with hb|hb
    · have hv : G a.val ≠ 2 ∧ G a.val ≠ -2 := by
        have he : w a.val%2=0 := (w_mod_eq_qbit _).trans hb
        exact ⟨fun h => hn ⟨a,hu,he,Or.inl h⟩,fun h => hn ⟨a,hu,he,Or.inr h⟩⟩
      have hz : G a.val=0 := by omega
      simp [hb,hz]
    · have hne : G a.val≠0 := by omega
      have hsq : (G a.val)^2≥1 := by
        rcases lt_or_gt_of_ne hne with hh|hh
        · have z := mul_nonneg (show 0≤-G a.val-1 by omega) (show 0≤-G a.val+1 by omega)
          nlinarith only [z]
        · have z := mul_nonneg (show 0≤G a.val-1 by omega) (show 0≤G a.val+1 by omega)
          nlinarith only [z]
      rw [hb]
      linarith only [hsq]
  have hh := Finset.sum_le_sum hP
  rw [Finset.sum_neg_distrib] at hh
  have hU : (∑ a ∈ half u,parityPhase a.val*(G a.val)^2)≤ -4032 := by
    have h := odd_count u hu
    omega
  have hE := lower (onHalf u) L (bound u)
  have hNorm : (∑ a : Label, |walsh L a.val|)=16384*(8192+s) := by
    have he (a : Label) : |walsh L a.val|=walsh L a.val := abs_of_nonneg (hR a.val a.property)
    simp only [he]
    rw [sum_labels (walsh L)]
    change S labels (walsh L)=_
    rw [total_raw_mass_diagonal]
    change 16384*L FlatRemoval.origin=_
    rw [hL0]
  have hm : (∑ a : Label,onHalf u a.val*(L a.val)^2)=
      16777216*(∑ a ∈ half u,parityPhase a.val*(G a.val)^2) := by
    simp only [onHalf,ite_mul,zero_mul,←Finset.sum_filter]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hl := hD a.val a.property
    rw [hOff a (Finset.mem_filter.mp ha).2,add_zero] at hl
    rw [←hl]
    ring
  rw [hNorm,hm] at hE
  have hQ : (8192+s)^2≤12288^2 := by
    have h := mul_nonneg (show 0≤12288-(8192+s) by omega) (show 0≤12288+(8192+s) by omega)
    nlinarith only [h]
  nlinarith only [hE,hU,hQ]

#print axioms even_test
end Zaremsky.BentCoset
