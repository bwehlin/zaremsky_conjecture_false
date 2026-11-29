import ZaremskyTailContainer
import Mathlib.Tactic.LinearCombination

namespace Zaremsky.QuadraticWalsh
open scoped BigOperators
open Zaremsky.AffineBaseline

variable {V : Type*} [AddCommGroup V] [Fintype V]

/-- Unnormalized Walsh sum of a quadratic phase tested at a character. -/
def transform (q : V → Bit) (a : V →+ Bit) : Int := ∑ x, phase (q x + a x)

private theorem phase_add (a b : Bit) : phase (a+b) = phase a * phase b := by
  revert a b
  decide

private theorem square_phase (a b c d e : Bit) (h : d = a+b+c+e) :
    phase (a+d+e) = phase (b+c) := by
  revert a b c d e
  decide

/-- The square reduces to a character sum on the polar radical. In
particular, no choice of a symplectic basis occurs in this formula. -/
theorem square_formula [DecidableEq (V →+ Bit)] (q : V → Bit) (B : V →+ (V →+ Bit))
    (hB : ∀ x t, B t x = q (x+t) + q x + q t + q 0)
    (a : V →+ Bit) :
    transform q a ^ 2 =
      (Fintype.card V : Int) * ∑ t,
        if B t = 0 then phase (q t + q 0 + a t) else 0 := by
  classical
  have expand (x t : V) :
      phase (q x + a x) * phase (q (x+t) + a (x+t)) =
          phase (q t+q 0+a t) * phase (B t x) := by
    simp only [← phase_add, map_add]
    have hh (qx qxt qt q0 ax at' b : Bit) (hb : b = qxt+qx+qt+q0) :
        (qx+ax)+(qxt+(ax+at')) = (qt+q0+at')+b := by
      revert qx qxt qt q0 ax at' b
      decide
    exact congrArg phase (hh _ _ _ _ _ _ _ (hB x t))
  unfold transform
  rw [pow_two, Finset.sum_mul]
  simp only [Finset.mul_sum]
  have hperm (x : V) :
      (∑ y, phase (q x+a x) * phase (q y+a y)) =
        ∑ t, phase (q x+a x) * phase (q (x+t)+a (x+t)) :=
    (Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)).symm
  simp only [hperm,expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.mul_sum, AffineBaseline.phase_sum]
  by_cases ht : B t = 0 <;> simp [ht,mul_comm]

noncomputable def radical (B : V →+ (V →+ Bit)) : Finset V := by
  classical
  exact Finset.univ.filter (fun t => B t = 0)

private theorem mem_radical (B : V →+ (V →+ Bit)) (t : V) :
    t ∈ radical B ↔ B t = 0 := by
  classical
  simp [radical]

/-- A positive zero-frequency coefficient forces the quadratic to be
constant on the polar radical, because the radical character sum is nonzero. -/
theorem radical_phase_trivial (q : V → Bit) (B : V →+ (V →+ Bit))
    (hB : ∀ x t, B t x = q (x+t) + q x + q t + q 0)
    (h0 : 0 < transform q (0 : V →+ Bit)) :
    ∀ t ∈ radical B, q t = q 0 := by
  classical
  intro t ht
  have hz := (mem_radical B t).mp ht
  by_cases he : q t = q 0
  · exact he
  exfalso
  let R (x : V) : Int := if B x = 0 then phase (q x + q 0) else 0
  have hneg (x : V) : R (x+t) = -R x := by
    have hsum : B (x+t) = B x := by rw [map_add,hz,add_zero]
    have hb := hB x t
    rw [hz, AddMonoidHom.zero_apply] at hb
    have hs (a b c d : Bit) (h : 0 = a+b+c+d) (he : c ≠ d) :
        phase (a+d) = -phase (b+d) := by
      revert a b c d
      decide
    by_cases hh : B x = 0
    · simp only [R,hsum,ite_eq_left hh]
      exact hs _ _ _ _ hb he
    · simp [R,hsum,hh]
  have hp := Fintype.sum_equiv (Equiv.addRight t) (fun x => R (x+t)) R (fun _ => rfl)
  simp only [hneg,Finset.sum_neg_distrib] at hp
  have hR : (∑ x, R x) = 0 := by omega
  have h := square_formula q B hB (0 : V →+ Bit)
  simp only [AddMonoidHom.zero_apply,add_zero] at h
  change _ = (Fintype.card V : Int) * ∑ x, R x at h
  rw [hR,mul_zero] at h
  exact (ne_of_gt (pow_pos h0 2)) h

/-- On the annihilator of the radical the squared spectrum is constant;
off it the spectrum vanishes. -/
theorem square_dichotomy (q : V → Bit) (B : V →+ (V →+ Bit))
    (hB : ∀ x t, B t x = q (x+t) + q x + q t + q 0)
    (h0 : 0 < transform q (0 : V →+ Bit)) (a : V →+ Bit) :
    transform q a ^ 2 =
      if ∀ t ∈ radical B, a t = 0 then (Fintype.card V : Int) * (radical B).card else 0 := by
  classical
  have hp := radical_phase_trivial q B hB h0
  rw [square_formula q B hB a]
  let C (t : V) : Int := if B t = 0 then phase (a t) else 0
  have hsum : (∑ t, if B t = 0 then phase (q t+q 0+a t) else 0) = ∑ t, C t := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : B t = 0
    · have h := hp t ((mem_radical B t).mpr ht)
      have hh : ∀ b : Bit, b+b=0 := by decide
      simp [C,ht,h,hh]
    · simp [C,ht]
  rw [hsum]
  by_cases ht : ∀ t ∈ radical B, a t = 0
  · rw [ite_eq_left ht]
    congr 1
    have h (t : V) : C t = if t ∈ radical B then 1 else 0 := by
      by_cases hz : B t = 0
      · have hm := (mem_radical B t).mpr hz
        simp [C,hz,hm,ht t hm,phase]
      · have hm : ¬ t ∈ radical B := fun he => hz ((mem_radical B t).mp he)
        simp [C,hz,hm]
    simp only [h,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hs : Finset.univ.filter (fun t => t ∈ radical B) = radical B := by ext; simp
    rw [hs]
  · rw [ite_eq_right ht]
    push Not at ht
    obtain ⟨t,hm,ht⟩ := ht
    have hz := (mem_radical B t).mp hm
    have hv (x : V) : C (x+t) = -C x := by
      have hB' : B (x+t) = B x := by rw [map_add,hz,add_zero]
      by_cases he : B x = 0
      · simp [C,hB',he,map_add,phase_add,show phase (a t) = -1 from ite_eq_right ht]
      · simp [C,hB',he]
    have hp := Fintype.sum_equiv (Equiv.addRight t) (fun x => C (x+t)) C (fun _ => rfl)
    simp only [hv,Finset.sum_neg_distrib] at hp
    have h : (∑ t, C t) = 0 := by omega
    rw [h,mul_zero]

#print axioms square_formula
#print axioms radical_phase_trivial
#print axioms square_dichotomy

end Zaremsky.QuadraticWalsh
