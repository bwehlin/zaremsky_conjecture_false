import ZaremskyHomology
import ZaremskyConjectureFalse

open scoped BigOperators
open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport

namespace Zaremsky

/-- The proof's boundary map, coefficientwise. -/
theorem d_apply_eq_sum {d r n : ℕ} (y : Chain (manhattanRips d r) (n + 1))
    (b : (manhattanRips d r).Face n) :
    Simplicial.FiniteSupport.d (manhattanRips d r) n y b =
      ∑ a ∈ y.support, if b.val ⊆ a.val then y a else 0 := by
  conv_lhs => rw [← Finsupp.sum_single y, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  simp only [d_coeff]
  congr! 2

/-- Nonacyclicity in the proof's chain complex gives a cycle that is not a
boundary in the statement's chain complex. -/
theorem exists_nonbounding_cycle {d r : ℕ} (h : ¬ Acyclic (manhattanRips d r)) :
    ∃ n, ∃ x : VRChain d r n, IsCycle x ∧ ¬ IsBoundary x := by
  simp only [Acyclic, not_forall, exists_prop] at h
  obtain ⟨n, x, hx, hb⟩ := h
  refine ⟨n, x, ?_, ?_⟩
  · cases n with
    | zero => trivial
    | succ n =>
      intro b
      have e := DFunLike.congr_fun (show Simplicial.FiniteSupport.d (manhattanRips d r) n x = 0 from hx) b
      exact (d_apply_eq_sum x b).symm.trans e
  · rintro ⟨y, hy⟩
    refine hb ⟨y, Finsupp.ext fun b => ?_⟩
    exact (d_apply_eq_sum (y : Chain (manhattanRips d r) (n + 1)) b).trans
      (hy b).symm

end Zaremsky
