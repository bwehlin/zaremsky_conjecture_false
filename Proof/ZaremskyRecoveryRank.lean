import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring

namespace Zaremsky.RecoveryRank

open scoped BigOperators

variable {I R B : Type*} [Fintype I] [Fintype R] [Fintype B]

/-- Evaluation of a column combination on a given sample. -/
def eval (Y : R → I → ℚ) (x : I → ℚ) (r : R) : ℚ := ∑ i, Y r i * x i

def signedForm (Y : R → I → ℚ) (w : R → ℚ) (x : I → ℚ) : ℚ :=
  ∑ r, w r * eval Y x r ^ 2

/-- The form written as a sum over ordered pairs of column indices. -/
theorem signedForm_gram (Y : R → I → ℚ) (w : R → ℚ) (x : I → ℚ) :
    signedForm Y w x =
      ∑ i, ∑ j, x i * x j * (∑ r, w r * Y r i * Y r j) := by
  unfold signedForm eval
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset R))]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset R))]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro r _
  ring

/-- A positive-definite restriction cut out by one linear condition per
recovery block injects into the positive sample rows plus those conditions.
No spectral theorem or eigenvalue computation is used. -/
theorem rank_le_positive_plus_constraints (Y : R → I → ℚ) (w : R → ℚ)
    [Fintype {r : R // 0 < w r}] (c : (I → ℚ) →ₗ[ℚ] (B → ℚ))
    (hpos : ∀ x, x ≠ 0 → c x = 0 → 0 < signedForm Y w x) :
    Fintype.card I ≤ Fintype.card {r : R // 0 < w r} + Fintype.card B := by
  let A : (I → ℚ) →ₗ[ℚ] ({r : R // 0 < w r} → ℚ) :=
    { toFun := fun x r => eval Y x r.val
      map_add' := by
        intro x y
        funext r
        simp only [eval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext r
        simp only [eval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl }
  let T := A.prod c
  have hk (x : I → ℚ) (hx : T x = 0) : x = 0 := by
    by_contra hn
    have hc : c x = 0 := congrArg Prod.snd hx
    have ha : A x = 0 := congrArg Prod.fst hx
    have hbad : signedForm Y w x ≤ 0 := by
      apply Finset.sum_nonpos
      intro r _
      by_cases h : 0 < w r
      · have hz : eval Y x r = 0 := congrFun ha ⟨r,h⟩
        simp [hz]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (sq_nonneg _)
    exact (not_lt_of_ge hbad) (hpos x hn hc)
  have hi : Function.Injective T := by
    intro x y h
    apply sub_eq_zero.mp
    apply hk
    rw [map_sub, h, sub_self]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] using h

/-- In particular, if the Gram is a positive scalar diagonal, there must
be at least as many positive rows as columns. -/
theorem scalar_gram_le_positive [DecidableEq I]
    (Y : R → I → ℚ) (w : R → ℚ) [Fintype {r : R // 0 < w r}]
    (d : ℚ) (hd : 0 < d)
    (hgram : ∀ i j, (∑ r, w r * Y r i * Y r j) = if i = j then d else 0) :
    Fintype.card I ≤ Fintype.card {r : R // 0 < w r} := by
  classical
  have hxpos (x : I → ℚ) (hx : x ≠ 0) : 0 < signedForm Y w x := by
    rw [signedForm_gram]
    simp only [hgram, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rcases Function.ne_iff.mp hx with ⟨i,hi⟩
    have hp : 0 < x i * x i * d := mul_pos (mul_self_pos.mpr hi) hd
    exact Finset.sum_pos' (fun j _ => mul_nonneg (mul_self_nonneg _) hd.le)
      ⟨i, Finset.mem_univ _, hp⟩
  have h := rank_le_positive_plus_constraints (B := Fin 0) Y w 0
    (fun x hx _ => hxpos x hx)
  simpa only [Fintype.card_fin, add_zero] using h

/-- For a signed Gram consisting of scalar-diagonal terms and
bipartite blocks, zeroing one signed shore sum per block suffices. -/
theorem bipartite_gram_le_positive_plus_blocks (Y : R → I → ℚ) (w : R → ℚ)
    [Fintype {r : R // 0 < w r}]
    (L U : (I → ℚ) →ₗ[ℚ] (B → ℚ)) (e : B → ℚ) (d : ℚ) (hd : 0 < d)
    (hform : ∀ x, signedForm Y w x =
      (∑ i, d * x i ^ 2) + ∑ b, e b * L x b * U x b) :
    Fintype.card I ≤ Fintype.card {r : R // 0 < w r} + Fintype.card B := by
  apply rank_le_positive_plus_constraints Y w L
  intro x hx hl
  rw [hform, hl]
  simp only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun j _ => mul_nonneg hd.le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos hd (sq_pos_of_ne_zero hi)⟩

/-- A negative-definite collection of block witnesses injects into
the negative sample coordinates. The comparison is over the rationals. -/
theorem rank_blocks_le_negative (Y : R → I → ℚ) (w : R → ℚ)
    [Fintype {r : R // w r < 0}] (L : (B → ℚ) →ₗ[ℚ] (I → ℚ))
    (hform : ∀ x, x ≠ 0 → signedForm Y w (L x) < 0) :
    Fintype.card B ≤ Fintype.card {r : R // w r < 0} := by
  let A : (I → ℚ) →ₗ[ℚ] ({r : R // w r < 0} → ℚ) :=
    { toFun := fun x r => eval Y x r.val
      map_add' := by
        intro x y
        funext r
        simp only [eval, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro a x
        funext r
        simp only [eval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ac_rfl }
  let T := A.comp L
  have hk (x : B → ℚ) (hx : T x = 0) : x = 0 := by
    by_contra hn
    have hbad : 0 ≤ signedForm Y w (L x) := by
      apply Finset.sum_nonneg
      intro r _
      by_cases hr : w r < 0
      · have hz : eval Y (L x) r = 0 := congrFun hx ⟨r,hr⟩
        simp [hz]
      · exact mul_nonneg (le_of_not_gt hr) (sq_nonneg _)
    exact (not_lt_of_ge hbad) (hform x hn)
  have hi : Function.Injective T := by
    intro x y h
    apply sub_eq_zero.mp
    apply hk
    rw [map_sub, h, sub_self]
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simpa only [Module.finrank_fintype_fun_eq_card] using h

/-- Sixteen sign rows whose distinguished column sums to four can
support at most ten columns with a positive scalar signed Gram. -/
theorem sixteen_scalar_gram [DecidableEq I] (Y : R → I → Int) (w : R → Int)
    (hcard : Fintype.card R = 16)
    (hsign : ∀ r, w r = 1 ∨ w r = -1) (hsum : (∑ r, w r) = 4)
    (hgram : ∀ i j, (∑ r, w r * Y r i * Y r j) = if i = j then 4 else 0) :
    Fintype.card I ≤ 10 := by
  classical
  let weight : R → ℚ := fun r => w r
  let C : R → I → ℚ := fun r i => Y r i
  letI : Fintype {r : R // 0 < weight r} := Fintype.ofFinite _
  have hsign' (r : R) : w r = 2 * (if 0 < weight r then (1 : Int) else 0) - 1 := by
    rcases hsign r with h | h <;> simp [weight, h, show ¬ (1 : ℚ) < 0 by decide]
  have hx : 2 * (Fintype.card {r : R // 0 < weight r} : Int) - 16 = 4 := by
    rw [← hsum]
    simp_rw [hsign', Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
    rw [Fintype.card_subtype]
    congr 2
    simp [Finset.sum_filter]
  have hcap : Fintype.card {r : R // 0 < weight r} = 10 := by omega
  rw [← hcap]
  apply scalar_gram_le_positive C weight 4 (by decide)
  intro i j
  have h := congrArg (fun x : Int => (x : ℚ)) (hgram i j)
  by_cases hij : i = j <;>
    simpa [hij, C, weight, Int.cast_sum, Int.cast_mul] using h

#print axioms rank_le_positive_plus_constraints
#print axioms scalar_gram_le_positive
#print axioms bipartite_gram_le_positive_plus_blocks
#print axioms rank_blocks_le_negative
#print axioms sixteen_scalar_gram

end Zaremsky.RecoveryRank
