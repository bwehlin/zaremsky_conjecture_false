import ZaremskySparseBaseline
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Zaremsky.BentCorrection
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples

/-- Bent energy control for signed, not necessarily positive, spectra. -/
theorem signed_bent_energy (f : Word → Int) :
    -(128 * (∑ a : Label, |walsh f a.val|)^2) ≤
      268435456 * (∑ x : Label, parityPhase x.val * (f x.val)^2) := by
  let A := walsh f
  have hcorr := corr_expand_for parityPhase A
  have hL : (∑ x : Label, parityPhase x.val * (walsh A x.val * walsh A x.val)) =
      ∑ y : Label, ∑ z : Label, A y.val * A z.val * walsh parityPhase (xorWord y.val z.val) := by
    rw [sum_labels (fun x => parityPhase x * (walsh A x * walsh A x))]
    have hR (y : Word) : (∑ z : Label, A y * A z.val * walsh parityPhase (xorWord y z.val)) =
        S labels (fun z => A y * A z * walsh parityPhase (xorWord y z)) :=
      sum_labels (fun z => A y * A z * walsh parityPhase (xorWord y z))
    simp only [hR]
    rw [sum_labels (fun y => S labels (fun z => A y*A z*walsh parityPhase (xorWord y z)))]
    exact hcorr
  have hterm (y z : Label) :
      (-128) * (|A y.val| * |A z.val|) ≤
        A y.val * A z.val * walsh parityPhase (xorWord y.val z.val) := by
    have h := bent_parity _ (xor_mem _ _ y.property z.property)
    have H : -(|A y.val| * |A z.val|) ≤ A y.val * A z.val := by
      simpa only [abs_mul] using neg_abs_le (A y.val * A z.val)
    have H' : A y.val * A z.val ≤ |A y.val| * |A z.val| := by
      simpa only [abs_mul] using le_abs_self (A y.val * A z.val)
    change walsh parityPhase (xorWord y.val z.val) = 128 ∨
      walsh parityPhase (xorWord y.val z.val) = -128 at h
    rcases h with h | h <;> rw [h] <;> linarith only [H,H']
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun y _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun z _ => hterm y z))
  rw [← hL] at h
  have hA (x : Label) : walsh A x.val = 16384 * f x.val :=
    walsh_involution f _ x.property
  simp only [hA] at h
  have hR :
      (∑ x : Label, parityPhase x.val * ((16384*f x.val)*(16384*f x.val))) =
      268435456 * (∑ x : Label, parityPhase x.val * (f x.val)^2) := by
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

/-- A scaled positive kernel and a sufficiently small perturbation
cannot produce an even off-origin value of magnitude two. -/
theorem correction_no_even_two (G L J : Word → Int) (m e : Int)
    (hm : 0 < m) (he : 0 ≤ e) (hsmall : 8*e ≤ m)
    (hL : L FlatRemoval.origin = 2*m+e)
    (hpos : ∀ a ∈ labels, 0 ≤ walsh L a)
    (hJ : ∀ a ∈ labels, -e ≤ J a ∧ J a ≤ e)
    (hdecomp : ∀ a ∈ labels, m * G a = L a + J a)
    (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (t : Word) (ht : t ∈ labels) (ht0 : 0 < bits t) :
    G t ≠ 2 ∧ G t ≠ -2 := by
  have aux (b : Bool) (hval : G t = 2*sgn b) : False := by
    let P (x : Word) := L x - sgn b * L (xorWord x t)
    have hp (x : Word) (hx : x ∈ labels) : 0 ≤ walsh P x := by
      have hh := hpos x hx
      cases b
      · have heP : P = fun x => L x - L (xorWord x t) := by
          funext x
          simp [P,sgn]
        rw [heP,walsh_translate_sub _ _ _ ht hx]
        unfold χ
        cases hd : dot x t <;> simp [sgn]
        omega
      · have heP : P = fun x => L x + L (xorWord x t) := by
          funext x
          simp [P,sgn,sub_eq_add_neg]
        rw [heP,walsh_translate_add _ _ _ ht hx]
        unfold χ
        cases hd : dot x t <;> simp [sgn]
        omega
    have hzero : xorWord FlatRemoval.origin t = t := by
      have hh (a : Word) : xorWord (List.replicate a.length false) a = a := by
        induction a with
        | nil => rfl
        | cons k a ih => simp [List.replicate_succ,xorWord,ih]
      change xorWord (List.replicate 14 false) t = t
      rw [← mem_words_length ht]
      exact hh t
    have hmass : P FlatRemoval.origin ≤ 2*e := by
      have h := hdecomp t ht
      rw [hval] at h
      have hj := hJ t ht
      cases b <;> simp [P,sgn,hzero,hL] at h ⊢ <;> omega
    have hp' (x : Word) (hx : x ∈ labels) : -2*e ≤ P x ∧ P x ≤ 2*e := by
      have hh := pd_bound_at_diagonal P hp x hx
      change -P FlatRemoval.origin ≤ P x ∧ P x ≤ P FlatRemoval.origin at hh
      omega
    apply bent_no_period t ht ht0
    intro x hx
    have hx' := xor_mem x t hx ht
    have H := hp' x hx
    have H0 := hdecomp x hx
    have H1 := hdecomp _ hx'
    have j0 := hJ x hx
    have j1 := hJ _ hx'
    have heq : G (xorWord x t) = sgn b * G x := by
      cases b
      · have hu : -4*e ≤ m*(G (xorWord x t)-G x) ∧ m*(G (xorWord x t)-G x) ≤ 4*e := by
          simp [P,sgn] at H
          rw [mul_sub,H0,H1]
          omega
        have hlt : 4*e < m := by omega
        have hD : G (xorWord x t)-G x = 0 := by
          by_cases h : G (xorWord x t)-G x = 0
          · exact h
          exfalso
          rcases lt_or_gt_of_ne h with hn | hn
          · have h' := mul_le_mul_of_nonneg_left (show G (xorWord x t)-G x ≤ -1 by omega) hm.le
            simp at h'
            omega
          · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ G (xorWord x t)-G x by omega) hm.le
            simp at h'
            omega
        simp [sgn]
        omega
      · have hu : -4*e ≤ m*(G (xorWord x t)+G x) ∧ m*(G (xorWord x t)+G x) ≤ 4*e := by
          simp [P,sgn] at H
          rw [mul_add,H0,H1]
          omega
        have hlt : 4*e < m := by omega
        have hD : G (xorWord x t)+G x = 0 := by
          by_cases h : G (xorWord x t)+G x = 0
          · exact h
          exfalso
          rcases lt_or_gt_of_ne h with hn | hn
          · have h' := mul_le_mul_of_nonneg_left (show G (xorWord x t)+G x ≤ -1 by omega) hm.le
            simp at h'
            omega
          · have h' := mul_le_mul_of_nonneg_left (show 1 ≤ G (xorWord x t)+G x by omega) hm.le
            simp at h'
            omega
        simp [sgn]
        omega
    have H0 := hpar x hx
    have H1 := hpar _ hx'
    have hmod : w (xorWord x t) % 2 = w x % 2 := by
      cases b <;> simp [sgn] at heq <;> omega
    unfold parityPhase
    rw [hmod]
  exact ⟨fun h => aux false (by simpa [sgn] using h), fun h => aux true (by simpa [sgn] using h)⟩

/-- This is the complete small-correction contradiction used for
quadratic masks of polar rank at least ten. The correction hypotheses
are symbolic, independent of the actual quadratic classification. -/
theorem small_correction_impossible (G L J : Word → Int) (m e : Int)
    (hm : 0 < m) (he : 0 ≤ e) (hsmall : 8*e ≤ m)
    (h0 : G FlatRemoval.origin = 2)
    (hL : L FlatRemoval.origin = 2*m+e)
    (hpos : ∀ a ∈ labels, 0 ≤ walsh L a)
    (hJ : ∀ a ∈ labels, -e ≤ J a ∧ J a ≤ e)
    (hdecomp : ∀ a ∈ labels, m * G a = L a + J a)
    (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (hNorm : (∑ a : Label, |walsh G a.val|) ≤ 100352) : False := by
  classical
  let o : Label := ⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩
  have hv (a : Label) : -2 ≤ G a.val ∧ G a.val ≤ 2 := by
    have hl := pd_bound_at_diagonal L hpos _ a.property
    change -L FlatRemoval.origin ≤ L a.val ∧ L a.val ≤ L FlatRemoval.origin at hl
    rw [hL] at hl
    have hh := hdecomp _ a.property
    have hj := hJ _ a.property
    constructor
    · by_contra! h
      have h' := mul_le_mul_of_nonneg_left (show G a.val ≤ -3 by omega) hm.le
      linarith only [h',hh,hl.1,hj.1,hsmall,he,hm]
    · by_contra! h
      have h' := mul_le_mul_of_nonneg_left (show 3 ≤ G a.val by omega) hm.le
      linarith only [h',hh,hl.2,hj.2,hsmall,he,hm]
  have hbits (a : Label) (hn : a ≠ o) : 0 < bits a.val := by
    have hh (t : Word) (hz : bits t = 0) : t = List.replicate t.length false := by
      induction t with
      | nil => rfl
      | cons b t ih =>
        cases b
        · have hz' : bits t = 0 := by simpa [bits] using hz
          simp [List.replicate_succ, ← ih hz']
        · simp [bits] at hz
    by_contra! h
    apply hn
    apply Subtype.ext
    change a.val = List.replicate 14 false
    exact (hh a.val (by omega)).trans (by rw [mem_words_length a.property])
  have hpoint (a : Label) :
      parityPhase a.val * G a.val ^ 2 ≤ (if a = o then 4 else 0) - qbit (bits a.val) := by
    have hp := hpar _ a.property
    rw [w_mod_eq_qbit] at hp
    rw [parityPhase_as_qbit]
    by_cases hh : a = o
    · subst a
      have ho : qbit (bits o.val) = 0 := by decide
      change (1-2*qbit (bits o.val)) * G FlatRemoval.origin ^ 2 ≤ _ - qbit (bits o.val)
      simp only [ho,h0,ite_true]
      norm_num
    · rw [ite_eq_right hh]
      have hq : qbit (bits a.val) = 0 ∨ qbit (bits a.val) = 1 := by
        unfold qbit
        split <;> simp
      rcases hq with hz | hz
      · have hb := correction_no_even_two G L J m e hm he hsmall hL hpos hJ hdecomp hpar
          a.val a.property (hbits a hh)
        have hdom := hv a
        have hg : G a.val = 0 := by omega
        simp [hz,hg]
      · have hn : G a.val ≠ 0 := by omega
        have hs : (1:Int) ≤ G a.val ^ 2 := by
          rcases lt_or_gt_of_ne hn with h | h
          · have h' := mul_nonneg (show 0 ≤ -G a.val-1 by omega)
              (show 0 ≤ -G a.val+1 by omega)
            nlinarith only [h']
          · have h' := mul_nonneg (show 0 ≤ G a.val-1 by omega)
              (show 0 ≤ G a.val+1 by omega)
            nlinarith only [h']
        rw [hz]
        change (-1 : Int) * G a.val ^ 2 ≤ -1
        linarith only [hs]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun a _ => hpoint a)
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hsum
  have hn : 8128 ≤ ∑ a : Label, qbit (bits a.val) := by
    rw [sum_labels (fun a => qbit (bits a))]
    exact odd_count_at_least_8128
  have hS : (∑ x : Label, parityPhase x.val * (G x.val)^2) ≤ -8124 := by omega
  let N := ∑ a : Label, |walsh G a.val|
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hNN := mul_nonneg (sub_nonneg.mpr hNorm) (show 0 ≤ 100352+N by omega)
  have hE := signed_bent_energy G
  change -(128*N^2) ≤ _ at hE
  nlinarith only [hE,hS,hNN]

#print axioms small_correction_impossible
#print axioms signed_bent_energy
#print axioms correction_no_even_two

end Zaremsky.BentCorrection
