import ZaremskyRecoveryRank

namespace Zaremsky.RecoveryBlocks
open scoped BigOperators
open Zaremsky.RecoveryRank

variable {I B R : Type*} [Fintype I] [Fintype B] [Fintype R]

noncomputable def shoreSum (a : B → I → ℚ) : (I → ℚ) →ₗ[ℚ] (B → ℚ) where
  toFun x b := ∑ i, a b i * x i
  map_add' := by
    intro x y
    funext b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem form_of_blocks [DecidableEq I] (Y : R → I → ℚ) (w : R → ℚ)
    (a b : B → I → ℚ) (d e : ℚ)
    (h : ∀ i j, (∑ r, w r * Y r i * Y r j) =
      (if i = j then d else 0) + e * ∑ k, (a k i * b k j + b k i * a k j))
    (x : I → ℚ) :
    signedForm Y w x =
      (∑ i, d * x i ^ 2) + ∑ k, (2*e) * shoreSum a x k * shoreSum b x k := by
  rw [signedForm_gram]
  have hrow (i : I) :
      (∑ j, x i * x j * (∑ r, w r * Y r i * Y r j)) =
        x i * x i * d + ∑ j, x i * x j * (e * ∑ k, (a k i * b k j + b k i * a k j)) := by
    simp only [h, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp only [hrow, Finset.sum_add_distrib]
  have hf : (∑ i, x i * x i * d) = ∑ i, d * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hf]
  congr 1
  calc
    _ = ∑ k, ∑ i, ∑ j,
        x i * x j * (e * (a k i * b k j + b k i * a k j)) := by
      simp only [← Finset.sum_add_distrib]
      simp_rw [Finset.mul_sum]
      have hswap (i : I) :
          (∑ j, ∑ k, x i * x j * (e * (a k i * b k j + b k i * a k j))) =
          ∑ k, ∑ j, x i * x j * (e * (a k i * b k j + b k i * a k j)) :=
        Finset.sum_comm
      simp only [hswap]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      change _ = (2*e) * (∑ i, a k i * x i) * (∑ i, b k i * x i)
      have hh : (2*e) * (∑ i, a k i * x i) * (∑ i, b k i * x i) =
          e * ((∑ i, a k i * x i) * (∑ i, b k i * x i)) +
          e * ((∑ i, b k i * x i) * (∑ i, a k i * x i)) := by ring
      rw [hh]
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The two selected coordinates per block give a negative direction.
The witness supports for different blocks are disjoint, encoded by the
evaluation identities on the left and right shore coefficients. -/
theorem negative_by_witnesses [DecidableEq I] [DecidableEq B]
    (Y : R → I → ℚ) (w : R → ℚ) [Fintype {r : R // w r < 0}]
    (a b : B → I → ℚ)
    (hform : ∀ x, signedForm Y w x =
      (∑ i, 4 * x i ^ 2) + ∑ k, (-16) * shoreSum a x k * shoreSum b x k)
    (l r : B → I) (L Rsign : B → ℚ)
    (hl : ∀ k, L k ^ 2 = 1) (hr : ∀ k, Rsign k ^ 2 = 1)
    (hbound : Function.Injective (fun p : B × Bool => if p.2 then r p.1 else l p.1))
    (hll : ∀ k p, a k (l p) = if k = p then L p else 0)
    (hlr : ∀ k p, a k (r p) = 0)
    (hrl : ∀ k p, b k (l p) = 0)
    (hrr : ∀ k p, b k (r p) = if k = p then Rsign p else 0) :
    Fintype.card B ≤ Fintype.card {r : R // w r < 0} := by
  classical
  let c (p : B × Bool) := if p.2 then r p.1 else l p.1
  let z (x : B → ℚ) (p : B × Bool) : ℚ :=
    (if p.2 then Rsign p.1 else L p.1) * x p.1
  let M : (B → ℚ) →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun x i => ∑ p : B × Bool, if c p = i then z x p else 0
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : c p = i
        · cases hflag : p.2 <;> simp [hp,z,hflag,mul_add]
        · simp [hp]
      map_smul' := by
        intro d x
        funext i
        simp only [z, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        split <;> ring }
  have hM (x : B → ℚ) (p : B × Bool) : M x (c p) = z x p := by
    change (∑ q, if c q = c p then z x q else 0) = z x p
    have he (q) : c q = c p ↔ q = p := ⟨fun h => hbound h, congrArg c⟩
    simp [he]
  have hrewrite (x : B → ℚ) (g : I → ℚ → ℚ) (hg : ∀ i, g i 0 = 0) :
      (∑ i, g i (M x i)) = ∑ p : B × Bool, g (c p) (z x p) := by
    have hsplit := Finset.sum_subset (Finset.subset_univ (Finset.univ.image c))
      (f := fun i => g i (M x i)) (fun i _ hi => by
        have hnot (p : B × Bool) : c p ≠ i := fun he =>
          hi (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, he⟩)
        change g i (∑ p, if c p = i then z x p else 0) = 0
        simp [hnot,hg])
    rw [← hsplit]
    rw [Finset.sum_image (fun p (_ : p ∈ Finset.univ) q _ h => hbound h)]
    apply Finset.sum_congr rfl
    intro p _
    rw [hM]
  have hshore (x : B → ℚ) (k : B) :
      shoreSum a (M x) k = x k ∧ shoreSum b (M x) k = x k := by
    constructor
    · change (∑ i, a k i * M x i) = _
      rw [hrewrite x (fun i y => a k i * y) (fun _ => mul_zero _), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, c, z, Bool.false_eq_true, if_false, if_true, hlr, zero_mul,
        add_zero, zero_add, hll]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← mul_assoc, ← pow_two, hl, one_mul]
    · change (∑ i, b k i * M x i) = _
      rw [hrewrite x (fun i y => b k i * y) (fun _ => mul_zero _), Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, c, z, Bool.false_eq_true, if_false, if_true, hrl, zero_mul,
        add_zero, zero_add, hrr]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← mul_assoc, ← pow_two, hr, one_mul]
  apply rank_blocks_le_negative Y w M
  intro x hx
  rw [hform]
  have hd (p : B × Bool) : z x p ^ 2 = x p.1 ^ 2 := by
    rcases p with ⟨k,p⟩
    cases p <;> simp [z, mul_pow, hl, hr]
  have hdiag : (∑ i, 4 * M x i ^ 2) = ∑ k, 8 * x k ^ 2 := by
    rw [hrewrite x (fun _ y => 4 * y ^ 2) (fun _ => by simp)]
    rw [Fintype.sum_prod_type]
    simp only [hd, Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [hdiag, (hshore x _).1, (hshore x _).2]
  rw [← Finset.sum_add_distrib]
  have he : (∑ k, (8 * x k ^ 2 + (-16) * x k * x k)) = -(∑ k, 8 * x k ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he, neg_lt_zero]
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun p _ => mul_nonneg (by decide) (sq_nonneg _))
    (show ∃ p ∈ Finset.univ, 0 < 8 * x p ^ 2 from ⟨k, Finset.mem_univ _, mul_pos (by decide) (sq_pos_of_ne_zero hk)⟩)

#print axioms form_of_blocks
#print axioms negative_by_witnesses

end Zaremsky.RecoveryBlocks
