import ZaremskyGeneralCarrierRemainder

namespace Zaremsky.DisjointCorrection
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples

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

/-- When a shift separates the correction supports, two quarter-unit
errors suffice, instead of the usual four quarter-unit errors. -/
theorem impossible (G L J : Word→Int) (s : Int)
    (hs : 0≤s ∧ 2*s<4096) (hL0 : L FlatRemoval.origin=8192+s)
    (hR : ∀ a∈labels,0≤walsh L a)
    (hdecomp : ∀ a∈labels,4096*G a=L a+J a)
    (hpar : ∀ a∈labels,G a%2=w a%2)
    (hJ : ∀ a : Label,-s≤J a.val ∧ J a.val≤s)
    (t : Label) (ht0 : t.val≠FlatRemoval.origin) (hOff : J t.val=0)
    (hdisj : ∀ x : Label, J x.val=0 ∨ J (xorEquiv t x).val=0)
    (hval : G t.val=2 ∨ G t.val= -2) : False := by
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
  have hP0 : P FlatRemoval.origin = s := by
    have hz : xorWord FlatRemoval.origin t.val = t.val :=
      xor_zero_left _ 14 (mem_words_length t.property)
    unfold P
    rw [hz,hL0]
    have hL : L t.val = 4096 * (2*sgn b) := by have h := hdecomp t t.property; rw [hOff,hb',add_zero] at h; exact h.symm
    rw [hL]
    cases b <;> simp [sgn]
  have hbound (x : Label) : -s ≤ P x.val ∧ P x.val ≤ s := by
    have h := pd_bound_at_diagonal P hp _ x.property
    change -P FlatRemoval.origin ≤ P x.val ∧ P x.val ≤ P FlatRemoval.origin at h
    rwa [hP0] at h
  apply bent_no_period t.val t.property (bits_pos t ht0)
  intro a ha
  let x : Label := ⟨a,ha⟩
  let y := xorEquiv t x
  have hx := hdecomp x.val x.property
  have hy := hdecomp y.val y.property
  have hxy := hbound x
  have hdef : P x.val=L x.val-sgn b*L y.val := rfl
  rw [hdef] at hxy
  have hJx := hJ x
  have hJy := hJ y
  have h := hdisj x
  change J x.val=0 ∨ J y.val=0 at h
  have hEq : G y.val=sgn b*G x.val := by
    cases b <;> simp only [sgn,if_true,if_false,Bool.false_eq_true,one_mul,neg_one_mul] at hxy ⊢ <;> omega
  have h₁ := hpar x.val x.property
  have h₂ := hpar y.val y.property
  have hm : w y.val%2=w x.val%2 := by cases b <;> simp [sgn] at hEq <;> omega
  change parityPhase y.val=parityPhase x.val
  simp only [parityPhase,hm]

#print axioms impossible
end Zaremsky.DisjointCorrection
