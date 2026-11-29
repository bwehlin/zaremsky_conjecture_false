import ZaremskyHalfScalars
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Involutive pairing with exact raw mass and energy. -/
namespace Zaremsky.HalfPairs
open scoped BigOperators
open Zaremsky.HalfScalars

private theorem sum_const_int {A : Type} (S : Finset A) (c : Int) :
    (∑ _a ∈ S, c) = (S.card : Int) * c := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.card_empty]; exact (Int.zero_mul c).symm
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, ih, Finset.card_insert_of_notMem hx, Int.natCast_add]
    simp [Int.add_mul, Int.add_comm]

private theorem sum_le_int {A : Type} (S : Finset A) (f g : A → Int)
    (h : ∀ a ∈ S, f a ≤ g a) : (∑ a ∈ S, f a) ≤ ∑ a ∈ S, g a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Int.le_refl]
  | insert a S ha ih =>
    have h₁ := h a (Finset.mem_insert_self a S)
    have h₂ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    omega

theorem uniform_cells {A : Type} (S : Finset A) (p q : A → Int) (c : Int)
    (_hpos : 0 < c)
    (hp : ∀ a ∈ S, 0 ≤ p a) (hq : ∀ a ∈ S, 0 ≤ q a)
    (hc : ∀ a ∈ S, p a + q a = c)
    (hM : (S.card : Int) * c = 16384)
    (hE : (∑ a ∈ S, HalfScalars.sq (p a - q a)) = HalfScalars.sq 8192) :
    ∀ a ∈ S, p a % 4096 = 0 ∧ q a % 4096 = 0 := by
  classical
  have hb (a : A) (ha : a ∈ S) : HalfScalars.sq (p a - q a) ≤ HalfScalars.sq c := by
    have hp' := hp a ha
    have hq' := hq a ha
    have hc' := hc a ha
    apply square_cmp <;> omega
  have hmax := sum_le_int S _ _ hb
  rw [hE, sum_const_int] at hmax
  have hm0 : (0 : Int) ≤ S.card := Int.natCast_nonneg _
  have hlim := Int.mul_le_mul_of_nonneg_left hmax hm0
  have hexp : (S.card : Int) * ((S.card : Int) * HalfScalars.sq c) =
      ((S.card : Int) * c) * ((S.card : Int) * c) := by
    unfold HalfScalars.sq
    ac_rfl
  rw [hexp, hM] at hlim
  unfold HalfScalars.sq at hlim
  have hcard : S.card = 1 ∨ S.card = 2 ∨ S.card = 4 := by
    have hs : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hs with h | h | h | h | h
    · rw [h] at hM; omega
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [h] at hM; omega
    · exact Or.inr (Or.inr h)
  rcases hcard with h | h | h
  · have h128 : c = 16384 := by rw [h] at hM; omega
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h
    intro a ha
    rw [hb] at ha
    have hba := Finset.mem_singleton.mp ha
    subst a
    have hh := hc b (by simp [hb])
    rw [h128] at hh
    rw [hb, Finset.sum_singleton] at hE
    exact one_pair _ _ hh hE
  · have h128 : c = 8192 := by rw [h] at hM; omega
    obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp h
    have ha := hc a (by simp [hs])
    have hb := hc b (by simp [hs])
    rw [h128] at ha hb
    rw [hs, Finset.sum_insert (by simpa using hab), Finset.sum_singleton] at hE
    have h' := two_pairs (p a) (q a) (p b) (q b) ha hb hE
    intro x hx
    rw [hs] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨h'.1,h'.2.1⟩
    · exact h'.2.2
  · have h128 : c = 4096 := by rw [h] at hM; omega
    intro a ha
    have hle := hb a ha
    have hcomp : (∑ x ∈ S.erase a, HalfScalars.sq (p x-q x)) ≤ ((S.erase a).card : Int) * HalfScalars.sq c := by
      have hh := sum_le_int (S.erase a) _ _ (fun x hx => hb x (Finset.mem_of_mem_erase hx))
      rwa [sum_const_int] at hh
    rw [Finset.card_erase_of_mem ha, h, h128] at hcomp
    have hsplit := Finset.sum_erase_add S (fun x => HalfScalars.sq (p x-q x)) ha
    rw [hE] at hsplit
    have heq : HalfScalars.sq (p a-q a) = HalfScalars.sq 4096 := by
      rw [h128] at hle
      unfold HalfScalars.sq at hle hcomp hsplit ⊢
      omega
    have hm := hc a ha
    rw [h128] at hm
    rcases sq_eq _ _ heq with he | he <;> omega

variable {A : Type} [Fintype A]

noncomputable def key (a : A) : Nat := (Fintype.equivFin A a).val

private theorem key_inj : Function.Injective (key (A := A)) :=
  fun _ _ h => (Fintype.equivFin A).injective (Fin.ext h)

noncomputable def reps (e : A ≃ A) : Finset A :=
  Finset.univ.filter (fun a => key a < key (e a))

private theorem reps_or_mate (e : A ≃ A) (ih : ∀ a, e (e a) = a)
    (hf : ∀ a, e a ≠ a) (a : A) : a ∈ reps e ∨ e a ∈ reps e := by
  simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and, ih]
  have hh : key (e a) ≠ key a := fun he => hf a (key_inj he)
  omega

private theorem sum_pair (e : A ≃ A) (ih : ∀ a, e (e a) = a)
    (hf : ∀ a, e a ≠ a) (v : A → Int) :
    (∑ a : A, v a) = ∑ a ∈ reps e, (v a + v (e a)) := by
  classical
  let S := reps e
  let T := S.image e
  have hdisc : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    change e x ∈ reps e at ha
    change x ∈ reps e at hx
    simp only [reps, Finset.mem_filter, Finset.mem_univ, true_and, ih] at ha hx
    omega
  have hall : S ∪ T = Finset.univ := by
    ext a
    constructor
    · intro _; exact Finset.mem_univ _
    · intro _
      rcases reps_or_mate e ih hf a with ha | ha
      · exact Finset.mem_union_left _ ha
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e a, ha, ih a⟩)
  rw [← hall, Finset.sum_union hdisc, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_image (fun a _ b _ h => e.injective h)

theorem paired_quarter (e : A ≃ A) (ih : ∀ a, e (e a) = a) (hf : ∀ a, e a ≠ a)
    (v : A → Int) (hv : ∀ a, 0 ≤ v a) (c : Int) (hcpos : 0 < c)
    (hunif : ∀ a, v a + v (e a) = 0 ∨ v a + v (e a) = c)
    (hmass : (∑ a : A, v a) = 16384)
    (henergy : (∑ a : A, HalfScalars.sq (v a - v (e a))) = 134217728) :
    ∀ a, v a % 4096 = 0 := by
  classical
  let S := (reps e).filter (fun a => v a + v (e a) ≠ 0)
  have zero_cells (a : A) (h : v a + v (e a) = 0) : v a = 0 ∧ v (e a) = 0 := by
    have h₁ := hv a
    have h₂ := hv (e a)
    omega
  have hm : (S.card : Int) * c = 16384 := by
    rw [sum_pair e ih hf] at hmass
    have he : (∑ a ∈ reps e, (v a + v (e a))) = ∑ a ∈ S, (v a + v (e a)) := by
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : v a + v (e a) = 0 <;> simp [h]
    rw [he] at hmass
    have hsum : (∑ a ∈ S, (v a + v (e a))) = ∑ _a ∈ S, c := by
      apply Finset.sum_congr rfl
      intro a ha
      exact (hunif a).resolve_left (Finset.mem_filter.mp ha).2
    rw [hsum, sum_const_int] at hmass
    exact hmass
  have hE : (∑ a ∈ S, HalfScalars.sq (v a - v (e a))) = HalfScalars.sq 8192 := by
    rw [sum_pair e ih hf] at henergy
    have heq (a : A) : HalfScalars.sq (v a - v (e a)) + HalfScalars.sq (v (e a) - v (e (e a))) =
        HalfScalars.sq (v a - v (e a)) + HalfScalars.sq (v a - v (e a)) := by
      have neg_sq (x : Int) : HalfScalars.sq (-x) = HalfScalars.sq x := by
        unfold HalfScalars.sq
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [ih, show v (e a) - v a = -(v a - v (e a)) by omega, neg_sq]
    simp_rw [heq] at henergy
    rw [Finset.sum_add_distrib] at henergy
    have hz : (∑ a ∈ reps e, HalfScalars.sq (v a - v (e a))) =
        ∑ a ∈ S, HalfScalars.sq (v a - v (e a)) := by
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : v a + v (e a) = 0
      · obtain ⟨h₀,h₁⟩ := zero_cells a h
        simp [h₀,h₁,HalfScalars.sq]
      · simp [h]
    rw [hz] at henergy
    unfold HalfScalars.sq
    change (∑ a ∈ S, HalfScalars.sq (v a - v (e a))) = (8192 : Int) * 8192
    omega
  have H := uniform_cells S v (fun a => v (e a)) c hcpos
    (fun a _ => hv a) (fun a _ => hv (e a))
    (fun a h => (hunif a).resolve_left (Finset.mem_filter.mp h).2) hm hE
  have use (b : A) (hb : b ∈ reps e) : v b % 4096 = 0 ∧ v (e b) % 4096 = 0 := by
    by_cases hh : v b + v (e b) = 0
    · obtain ⟨h₁,h₂⟩ := zero_cells b hh
      simp [h₁,h₂]
    · exact H b (Finset.mem_filter.mpr ⟨hb,hh⟩)
  intro a
  rcases reps_or_mate e ih hf a with ha | ha
  · exact (use a ha).1
  · have h := (use (e a) ha).2
    rwa [ih] at h

#print axioms uniform_cells
#print axioms paired_quarter
end Zaremsky.HalfPairs
