import ZaremskyResidualSamples
import ZaremskyRecoveryRank

namespace Zaremsky.HighFlatObstruction

open scoped BigOperators
open Zaremsky.Fourier Zaremsky.ResidualSamples

def cross (v a b : Word) : Word := xorWord (xorWord v a) b

theorem no_large_diagonal_block {I : Type*} [Fintype I] [DecidableEq I]
    (r : Word → Int) (h0 : r FlatRemoval.origin = 4)
    (hn : ∀ a ∈ labels, 0 ≤ walsh r a)
    (hq : ∀ a ∈ labels, walsh r a % 4096 = 0)
    (v : Word) (hv : v ∈ labels) (d : Int) (hd : d = 1 ∨ d = -1) (hval : r v = d)
    (u : I → Word) (hu : ∀ i, u i ∈ labels)
    (hz : ∀ i j, i ≠ j → r (cross v (u i) (u j)) = 0) :
    Fintype.card I ≤ 10 := by
  let wt (s : Slot r) : Int := d * χ v s.1.val
  let Y (s : Slot r) (i : I) : Int := χ (u i) s.1.val
  have hd' : d * d = 1 := by rcases hd with h | h <;> rw [h] <;> decide
  have hw (s : Slot r) : wt s = 1 ∨ wt s = -1 := by
    unfold wt χ sgn
    rcases hd with h | h <;> rw [h] <;> cases dot v s.1.val <;> decide
  have hsum : (∑ s, wt s) = 4 := by
    unfold wt
    rw [← Finset.mul_sum, sum_slots_character r hn hq v hv, hval]
    rw [← mul_assoc, mul_comm d 4, mul_assoc, hd', mul_one]
  apply RecoveryRank.sixteen_scalar_gram Y wt (sixteen_slots r h0 hn hq) hw hsum
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    simpa only [mul_assoc, Y, chi_sq, mul_one] using hsum
  · rw [ite_eq_right hij]
    have hchar (a : Word) : χ (cross v (u i) (u j)) a = χ v a * χ (u i) a * χ (u j) a := by
      unfold cross
      rw [chi_xorWord a _ _ ((mem_words_length (xor_mem _ _ hv (hu i))).trans
          (mem_words_length (hu j)).symm),
        chi_xorWord a _ _ ((mem_words_length hv).trans (mem_words_length (hu i)).symm)]
    have hm : cross v (u i) (u j) ∈ labels := xor_mem _ _ (xor_mem _ _ hv (hu i)) (hu j)
    change (∑ a : Slot r, (d * χ v a.1.val) * χ (u i) a.1.val * χ (u j) a.1.val) = 0
    have hh (a : Slot r) : (d * χ v a.1.val) * χ (u i) a.1.val * χ (u j) a.1.val =
        d * χ (cross v (u i) (u j)) a.1.val := by rw [hchar]; ac_rfl
    simp only [hh, ← Finset.mul_sum]
    rw [sum_slots_character r hn hq _ hm, hz i j hij]
    simp

#print axioms no_large_diagonal_block

end Zaremsky.HighFlatObstruction
