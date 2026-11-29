import ZaremskyShortTradeOrthogonality
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Zaremsky.ShortTrade
open scoped BigOperators
open Zaremsky.AffineBaseline

noncomputable section
variable {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance (priority := low) (A : Type*) : DecidableEq A := Classical.decEq A
local instance : Fintype (Dual T) := by
  letI : Finite (Dual T) := Finite.of_injective (fun a : Dual T => (a : T → Bit))
    (fun _ _ h => LinearMap.ext (congrFun h))
  exact Fintype.ofFinite _

private theorem phase_add (a b : Bit) : phase (a+b)=phase a*phase b := by revert a b; decide
private theorem two (a : Bit) : a+a=0 := by revert a; decide

def testSum (S : Finset T) (a : Dual T) : Int := ∑ x ∈ S, phase (a x)

theorem dual_card : Fintype.card (Dual T)=Fintype.card T := by
  rw [Module.card_eq_pow_finrank (K:=Bit) (V:=Dual T),Module.card_eq_pow_finrank (K:=Bit) (V:=T)]
  rw [Subspace.dual_finrank_eq]

private theorem evaluate_dual (x : T) :
    (∑ a : Dual T, phase (a x)) = if x=0 then (Fintype.card (Dual T):Int) else 0 := by
  classical
  let E : Dual T →+ Bit :=
    ⟨⟨fun a => a x,rfl⟩,fun _ _ => rfl⟩
  have he : E=0 ↔ x=0 := by
    constructor
    · intro h
      by_contra hx
      obtain ⟨a,ha⟩ := sep hx
      have hz := DFunLike.congr_fun h a
      exact zero_ne_one (hz.symm.trans ha)
    · intro hz
      subst x
      ext a
      exact map_zero a
  have h := phase_sum E
  by_cases hx : x=0
  · rw [if_pos hx]
    exact h.trans (if_pos (he.mpr hx))
  · rw [if_neg hx]
    exact h.trans (if_neg (hx ∘ he.mp))

/-- Unnormalized Parseval restricted to an indicator. -/
theorem support_parseval (S : Finset T) :
    (∑ a : Dual T, testSum S a ^ 2) = (Fintype.card T : Int)*S.card := by
  classical
  have H (x y : T) : x+y=0 ↔ x=y := by
    have h2 (z : T) : z+z=0 := CubicNormalForm.binary_add_self z
    constructor
    · intro h
      calc x=x+(y+y) := by rw [h2,add_zero]
           _ = y := by rw [← add_assoc,h,zero_add]
    · intro h
      rw [h,h2]
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ a : Dual T, phase (a (x+y)) := by
      unfold testSum
      simp only [pow_two,map_add,phase_add,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      exact mul_comm _ _
    _ = _ := by
      simp_rw [evaluate_dual,H,dual_card (T:=T)]
      rw [Finset.sum_congr rfl (fun x hx => Finset.sum_eq_single x
        (fun y _ hy => if_neg (Ne.symm hy)) (fun h => (h hx).elim))]
      simp [nsmul_eq_mul,mul_comm]

omit [Fintype T] in
private theorem nontrivial_split (S : Finset T) (h0 : 0 ∈ S)
    (hspan : Submodule.span Bit (↑S : Set T)=⊤) (a : Dual T) (ha : a≠0) :
    (S.filter (fun x => a x=0)).Nonempty ∧ (S.filter (fun x => a x=1)).Nonempty := by
  refine ⟨⟨0,Finset.mem_filter.mpr ⟨h0,map_zero a⟩⟩,?_⟩
  by_contra H
  have hh : Submodule.span Bit (↑S : Set T) ≤ LinearMap.ker a := by
    apply Submodule.span_le.mpr
    intro x hx
    have hn : a x≠1 := fun he => H ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩
    have hb (v : Bit) : v=0 ∨ v=1 := by revert v; decide
    exact (hb _).resolve_right hn
  rw [hspan,top_le_iff,LinearMap.ker_eq_top] at hh
  exact ha hh

omit [Fintype T] in
private theorem split_total (S : Finset T) (a : Dual T) :
    (S.filter (fun x => a x=0)).card+(S.filter (fun x => a x=1)).card=S.card := by
  classical
  have H (x : T) : ¬a x=0 ↔ a x=1 := by
    have h (a : Bit) : a≠0 ↔ a=1 := by revert a; decide
    exact h _
  have hd : Disjoint (S.filter (fun x => a x=0)) (S.filter (fun x => a x=1)) := by
    apply Finset.disjoint_left.mpr
    intro x h₀ h₁
    exact zero_ne_one ((Finset.mem_filter.mp h₀).2.symm.trans (Finset.mem_filter.mp h₁).2)
  have hU : S.filter (fun x => a x=0) ∪ S.filter (fun x => a x=1) = S := by
    ext x
    by_cases h : a x=0
    · simp [h]
    · simp [h,(H _).mp h]
  rw [← Finset.card_union_of_disjoint hd,hU]

omit [Fintype T] in
private theorem eval_testSum (S : Finset T) (a : Dual T) :
    testSum S a = 2*((S.filter (fun x => a x=0)).card : Int)-S.card := by
  classical
  have h (a : Bit) : phase a = 2*(if a=0 then 1 else 0)-1 := by revert a; decide
  simp only [testSum,h,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one]

theorem small_spanning_card (S : Finset T) (h0 : 0 ∈ S)
    (hspan : Submodule.span Bit (↑S : Set T)=⊤) (h : QuadraticOrth S)
    (hs : S.card=8 ∨ S.card=10) :
    (S.card=8 ∧ Fintype.card T=8) ∨ (S.card=10 ∧ Fintype.card T=16) := by
  classical
  let v (a : Dual T) := testSum S a ^ 2
  have hn : ∀ a : Dual T, a≠0 → v a=if S.card=8 then 0 else 4 := by
    intro a ha
    obtain ⟨h₀,h₁⟩ := nontrivial_split S h0 hspan a ha
    have m₀ := affine_minimum _ (split_orthogonal S h a 0) h₀
    have m₁ := affine_minimum _ (split_orthogonal S h a 1) h₁
    have e₀ := affine_even _ (split_orthogonal S h a 0)
    have e₁ := affine_even _ (split_orthogonal S h a 1)
    have ht := split_total S a
    unfold v
    rw [eval_testSum]
    rcases hs with hs|hs
    · have he : (S.filter (fun x => a x=0)).card=4 := by omega
      norm_num [he,hs]
    · have he : (S.filter (fun x => a x=0)).card=4 ∨
          (S.filter (fun x => a x=0)).card=6 := by omega
      rcases he with h'|h' <;> norm_num [h',hs]
  have hz : v 0=(S.card:Int)^2 := by simp [v,testSum,phase,nsmul_eq_mul]
  have hP := support_parseval S
  change (∑ a, v a) = _ at hP
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:Dual T)),hz] at hP
  have hsum :
      ∑ a ∈ (Finset.univ : Finset (Dual T)).erase (0:Dual T), v a =
        ((Fintype.card T - 1 : Nat) : Int)*(if S.card=8 then 0 else 4) := by
    have he : ((Finset.univ : Finset (Dual T)).erase 0).card = Fintype.card T-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,dual_card]
    rw [Finset.sum_congr rfl (fun a ha => hn a (Finset.mem_erase.mp ha).1),
      Finset.sum_const,nsmul_eq_mul,he]
  rw [hsum] at hP
  have hN : 0<Fintype.card T := Fintype.card_pos
  rcases hs with hs|hs
  · left
    refine ⟨hs,?_⟩
    norm_num [hs] at hP
    omega
  · right
    refine ⟨hs,?_⟩
    norm_num [hs] at hP
    omega

#print axioms small_spanning_card
end
end Zaremsky.ShortTrade
