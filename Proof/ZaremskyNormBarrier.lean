import ZaremskyWalshNorm

namespace Zaremsky.NormBarrier
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.WalshNorm

private theorem saturation (G : Word → Int) (hN : rawNorm G ≤ 49152)
    (x : Label) (b : Bool) (hx : G x.val = 3*sgn b) :
    ∀ a : Label, |walsh G a.val| = sgn b * walsh G a.val * χ x.val a.val := by
  let E (a : Label) := |walsh G a.val| - sgn b * walsh G a.val * χ x.val a.val
  have hE (a : Label) : 0 ≤ E a := by
    have h := le_abs_self (walsh G a.val)
    have h' := neg_abs_le (walsh G a.val)
    rcases chi_cases x.val a.val with hc | hc <;> cases b <;> simp [E,hc,sgn] <;> omega
  have H : (∑ a : Label, E a) = rawNorm G - sgn b * (16384*G x.val) := by
    change (∑ a : Label, (|walsh G a.val| - sgn b * walsh G a.val * χ x.val a.val)) = _
    simp only [Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,inverse_sum,rawNorm]
  have hsum : (∑ a : Label, E a) = 0 := by
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset Label)) (fun a _ => hE a)
    rw [H,hx] at h ⊢
    cases b <;> simp [sgn] at h ⊢ <;> omega
  intro a
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hE a)).mp hsum a (Finset.mem_univ a)
  exact sub_eq_zero.mp h

/-- Distinct saturated sites would force a nonzero period of the bent
parity. This uses signs on the signed spectrum, not positivity. -/
theorem saturation_unique (G : Word → Int) (hN : rawNorm G ≤ 49152)
    (hpar : ∀ x ∈ labels, G x % 2 = w x % 2)
    (x y : Label) (hx : |G x.val| = 3) (hy : |G y.val| = 3) : x=y := by
  by_contra hxy
  obtain ⟨b,hb⟩ : ∃ b : Bool, G x.val = 3*sgn b := by
    rcases (abs_eq (show (0:Int) ≤ 3 by decide)).mp hx with h | h
    · exact ⟨false,h.trans (by decide)⟩
    · exact ⟨true,h.trans (by decide)⟩
  obtain ⟨c,hc⟩ : ∃ c : Bool, G y.val = 3*sgn c := by
    rcases (abs_eq (show (0:Int) ≤ 3 by decide)).mp hy with h | h
    · exact ⟨false,h.trans (by decide)⟩
    · exact ⟨true,h.trans (by decide)⟩
  let t := xorEquiv y x
  have ht : 0 < bits t.val := by
    by_contra! h
    apply hxy
    apply Subtype.ext
    exact xor_bits_zero_eq x.val y.val ((mem_words_length x.property).trans
      (mem_words_length y.property).symm) (by change bits t.val = 0; omega)
  have hchar (a : Label) (ha : walsh G a.val ≠ 0) :
      χ a.val t.val = sgn b*sgn c := by
    have hb' := saturation G hN x b hb a
    have hc' := saturation G hN y c hc a
    change χ a.val (xorWord x.val y.val) = _
    rw [chi_symm a.val (xorWord x.val y.val),
      chi_xorWord _ _ _ ((mem_words_length x.property).trans (mem_words_length y.property).symm)]
    rcases chi_cases x.val a.val with h1|h1 <;> rcases chi_cases y.val a.val with h2|h2 <;>
      cases b <;> cases c <;> simp [h1,h2,sgn] at hb' hc' ⊢ <;> omega
  let T := fun z => G (xorWord z t.val)
  let C := fun z => (sgn b*sgn c)*G z
  have he (a : Label) : walsh T a.val = walsh C a.val := by
    change walsh (fun z => G (xorWord z t.val)) a.val = _
    rw [walsh_translate _ _ _ t.property a.property]
    change _ = walsh (fun z => (sgn b*sgn c)*G z) _
    rw [scale]
    by_cases ha : walsh G a.val = 0
    · simp [ha]
    · rw [hchar a ha]
  apply bent_no_period t.val t.property ht
  intro z hz
  have H : walsh (walsh T) z = walsh (walsh C) z := walsh_congr he z
  rw [walsh_involution _ _ hz,walsh_involution _ _ hz] at H
  change 16384 * G (xorWord z t.val) = 16384 * ((sgn b*sgn c)*G z) at H
  have h := hpar _ (xorEquiv t ⟨z,hz⟩).property
  change G (xorWord z t.val) % 2 = w (xorWord z t.val) % 2 at h
  have hz' := hpar _ hz
  have E : w (xorWord z t.val) % 2 = w z % 2 := by
    cases b <;> cases c <;> simp [sgn] at H <;> omega
  unfold parityPhase
  rw [E]

private theorem bent_norm : rawNorm parityPhase = 16384*128 := by
  have h (a : Label) : |walsh parityPhase a.val| = 128 := by
    have H := bent_parity a.val a.property
    change walsh parityPhase a.val = 128 ∨ walsh parityPhase a.val = -128 at H
    rcases H with h|h <;> rw [h] <;> decide
  simp only [rawNorm,h,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,
    Zaremsky.TailProjection.nat_card_label]
  rfl

/-- An integral lift of the bent parity cannot have normalized Fourier
norm at most three. The entire argument uses exact integers. -/
theorem norm_three_impossible (G : Word → Int)
    (hpar : ∀ x ∈ labels, G x % 2 = w x % 2) (hN : rawNorm G ≤ 49152) : False := by
  classical
  let Q := fun x => G x*G x
  let R := fun x => Q x*Q x
  let E (x : Word) : Int := if |G x| = 3 then -96 else 0
  have hQ : rawNorm Q ≤ 147456 := by
    have H := norm_mul G G
    have hp := mul_nonneg (sub_nonneg.mpr hN)
      (show 0 ≤ 49152+rawNorm G from add_nonneg (by decide) (norm_nonneg G))
    change 16384 * rawNorm Q ≤ rawNorm G * rawNorm G at H
    nlinarith only [H,hp]
  have hR : rawNorm R ≤ 1327104 := by
    have H := norm_mul Q Q
    have hp := mul_nonneg (sub_nonneg.mpr hQ)
      (show 0 ≤ 147456+rawNorm Q from add_nonneg (by decide) (norm_nonneg Q))
    change 16384 * rawNorm R ≤ rawNorm Q * rawNorm Q at H
    nlinarith only [H,hp]
  have hE : rawNorm E ≤ 1572864 := by
    by_cases h : ∃ x : Label, |G x.val| = 3
    · obtain ⟨a,ha⟩ := h
      have H : rawNorm E = rawNorm (fun y => if y=a.val then -96 else 0) := by
        apply norm_congr
        intro x
        have he : |G x.val| = 3 ↔ x.val = a.val :=
          ⟨fun hx => congrArg Subtype.val (saturation_unique G hN hpar x a hx ha),
            fun hx => hx ▸ ha⟩
        simp only [E,he]
      rw [H,norm_spike a]
      decide
    · have H : rawNorm E = rawNorm (fun _ => 0) := by
        apply norm_congr
        intro x
        exact ite_eq_right (fun hx => h ⟨x,hx⟩)
      rw [H,norm_const]
      decide
  have hpol (x : Label) :
      3*parityPhase x.val = (3 + (-8)*Q x.val) + 2*R x.val + E x.val := by
    have hb := point_bound G x
    have h := hpar _ x.property
    have hup : G x.val ≤ 3 := by have H := le_abs_self (G x.val); omega
    have hlo : -3 ≤ G x.val := by have H := neg_abs_le (G x.val); omega
    unfold parityPhase
    rw [← h]
    have table (z : Int) (hl : -3 ≤ z) (hu : z ≤ 3) :
        3*sgn (decide (z%2=1)) =
          (3+(-8)*(z*z))+2*((z*z)*(z*z))+(if |z|=3 then -96 else 0) := by
      have hj : z = -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      rcases hj with h|h|h|h|h|h|h <;> rw [h] <;> decide
    exact table _ hlo hup
  have HE := norm_congr (f:=fun x => 3*parityPhase x)
    (g:=fun x => (3+(-8)*Q x)+2*R x+E x) hpol
  have H₁ := norm_add (fun _ => (3:Int)) (fun x => (-8)*Q x)
  have H₂ := norm_add (fun x => 3+(-8)*Q x) (fun x => 2*R x)
  have H₃ := norm_add (fun x => (3+(-8)*Q x)+2*R x) E
  rw [norm_const,norm_scale] at H₁
  rw [norm_scale] at H₂
  rw [norm_scale,bent_norm] at HE
  norm_num at HE H₁ H₂
  simp only [neg_mul, Int.reduceNeg] at HE H₁ H₂ H₃
  omega

#print axioms norm_three_impossible
end Zaremsky.NormBarrier
