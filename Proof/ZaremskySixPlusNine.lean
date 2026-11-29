import ZaremskyShortTradeRigidity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Zaremsky.SixPlusNine
open scoped BigOperators
abbrev Nine := Fin 9

/-- Exact scalar endgame: equality in the row bound would make
the total 63 modulo 16, not 27. -/
theorem scalar_impossible (A B : Nine → Int)
    (hA : ∑ i, A i ≤ -45) (hB : 27 ≤ ∑ i, B i)
    (hb : ∀ i, -9 ≤ B i ∧ B i ≤ 7)
    (hdiff : (∑ i, B i^2) = (∑ i, A i^2)+288) : False := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Nine) (fun _ => (1:Int)) A
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Int.reduceNatCast] at hc
  norm_num at hc
  have ha := mul_nonneg (show 0 ≤ -(∑ i,A i)-45 by omega)
    (show 0 ≤ -(∑ i,A i)+45 by omega)
  have hA₂ : (225:Int)≤∑ i,A i^2 := by nlinarith only [hc,ha]
  have hB₂ : (∑ i, B i^2) ≤ 567-2*(∑ i, B i) := by
    have hpoint (i : Nine) : B i^2 ≤ 63-2*B i := by
      have h := mul_nonneg (sub_nonneg.mpr (hb i).2) (show 0≤B i+9 by have := (hb i).1; omega)
      nlinarith only [h]
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpoint i)
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at h
    norm_num at h
    exact h
  have hBsum : (∑ i, B i)=27 := by omega
  have hBsq : (∑ i, B i^2)=513 := by omega
  have hterm (i : Nine) : 0≤(7-B i)*(B i+9) :=
    mul_nonneg (sub_nonneg.mpr (hb i).2) (by have := (hb i).1; omega)
  have hsum : (∑ i, (7-B i)*(B i+9))=0 := by
    have hf (i : Nine) : (7-B i)*(B i+9)=63-2*B i-B i^2 := by ring
    simp only [hf,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,hBsum,hBsq]
    decide
  have hb' (i : Nine) : B i=7 ∨ B i= -9 := by
    have H := Finset.single_le_sum (fun i _ => hterm i) (Finset.mem_univ i)
    rw [hsum] at H
    have H' := le_antisymm H (hterm i)
    rcases mul_eq_zero.mp H' with h|h <;> omega
  have hpoint (i : Nine) : B i=7-16*(if B i=7 then 0 else 1) := by
    rcases hb' i with h|h
    · rw [h]
      decide
    · rw [h]
      decide
  have hsum' : (∑ i, B i)=63-16*(∑ i : Nine, if B i=7 then 0 else (1:Int)) := by
    conv_lhs => rw [Finset.sum_congr rfl (fun i _ => hpoint i)]
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rfl
  omega

def row (M : Nine → Nine → Int) (i : Nine) : Int := ∑ j, M i j
def col (M : Nine → Nine → Int) (j : Nine) : Int := ∑ i, M i j

private theorem square_rows (M : Nine → Nine → Int) :
    (∑ i, row M i ^ 2) = ∑ j : Nine, ∑ k : Nine, ∑ i : Nine, M i j * M i k := by
  simp only [row,pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

private theorem odd_row_bound (v : Nine → Int)
    (h : ∀ i, v i=1 ∨ v i= -1) (hp : ∏ i, v i = -1) :
    -9≤∑ i,v i ∧ ∑ i,v i≤7 := by
  have hl (i : Nine) : -1≤v i := by rcases h i with h|h <;> omega
  have hu (i : Nine) : v i≤1 := by rcases h i with h|h <;> omega
  have hL := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hl i)
  have hEq : ∃ i, v i= -1 := by
    by_contra! H
    have e (i : Nine) : v i=1 := (h i).resolve_right (H i)
    rw [show v = fun _ => 1 from funext e] at hp
    simp at hp
  obtain ⟨i,hi⟩ := hEq
  have hUpper := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => hu j)
  have hErase := Finset.sum_erase_add Finset.univ v (Finset.mem_univ i)
  have hN : (Finset.univ.erase i).card=8 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,hN] at hL hUpper
  omega

/-- The residual nine-by-nine sign matrices required by the six-good
coordinates cannot exist. The ordered Gram difference is exact. -/
theorem matrix_impossible (A B : Nine → Nine → Int)
    (hA : ∀ j, col A j≤ -5) (hB : ∀ j, 3≤col B j)
    (hsign : ∀ i j, B i j=1 ∨ B i j= -1)
    (hneg : ∀ i, ∏ j, B i j = -1)
    (hGram : ∀ j k, (∑ i, B i j*B i k) - (∑ i, A i j*A i k)=if j=k then 0 else 4) :
    False := by
  apply scalar_impossible (row A) (row B)
  · unfold row
    rw [Finset.sum_comm]
    change (∑ j, col A j)≤ -45
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hA j)
    simpa [nsmul_eq_mul] using h
  · unfold row
    rw [Finset.sum_comm]
    change 27≤∑ j,col B j
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hB j)
    simpa [nsmul_eq_mul] using h
  · intro i
    exact odd_row_bound (B i) (hsign i) (hneg i)
  · rw [square_rows,square_rows]
    have hdiff : (∑ j : Nine, ∑ k : Nine, ∑ i : Nine, B i j*B i k) -
        (∑ j : Nine, ∑ k : Nine, ∑ i : Nine, A i j*A i k) = 288 := by
      have hh : (∑ j : Nine, ∑ k : Nine, ∑ i : Nine, B i j*B i k) -
          (∑ j : Nine, ∑ k : Nine, ∑ i : Nine, A i j*A i k) =
          ∑ j : Nine, ∑ k : Nine, (if j=k then (0:Int) else 4) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun k _ => hGram j k)
      rw [hh]
      have he (j k : Nine) : (if j=k then (0:Int) else 4) = 4-(if k=j then 4 else 0) := by
        by_cases h : j=k <;> simp [h,eq_comm]
      simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      decide
    omega

#print axioms matrix_impossible
end Zaremsky.SixPlusNine
