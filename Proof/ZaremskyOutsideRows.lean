import ZaremskyEighthCondense

namespace Zaremsky.OutsideRows
open scoped BigOperators
open Zaremsky.EighthGoodPair Zaremsky.EighthCondense Zaremsky.OutsideTriple

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]

def negatives (M : Law A I) (B : Finset I) (a : A) : Finset (Outside B) :=
  Finset.univ.filter (fun i=>M.y a i.val= -1)

theorem neg_le (M : Law A I) (B : Finset I) (a : A) :
    (negatives M B a).card≤Fintype.card (Outside B) := Finset.card_le_univ _

theorem outside_sum (M : Law A I) (B : Finset I) (a : A) :
    (∑ i : Outside B,M.y a i.val)=Fintype.card (Outside B)-2*((negatives M B a).card:Int) := by
  have h (i : Outside B) : M.y a i.val=1-2*(if M.y a i.val= -1 then 1 else 0) := by
    rcases M.sign a i.val with h|h <;> simp [h]
  rw [Finset.sum_congr rfl (fun i _=>h i)]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,negatives]

theorem outside_prod (M : Law A I) (B : Finset I) (a : A) :
    (∏ i : Outside B,M.y a i.val)=(-1:Int)^(negatives M B a).card := by
  have h (i : Outside B) : M.y a i.val=if M.y a i.val= -1 then -1 else 1 := by
    rcases M.sign a i.val with h|h <;> simp [h]
  rw [Finset.prod_congr rfl (fun i _=>h i),←Finset.prod_filter,Finset.prod_const]
  rfl

theorem factor_product (M : Law A I) (B : Finset I) (a : A) :
    (∏ i : Outside B,M.y a i.val)*(∏ i∈B,M.y a i)=M.s := by
  have H := Finset.prod_sdiff (f:=M.y a) (Finset.subset_univ B)
  change (∏ i∈Finset.univ\B,M.y a i)*(∏ i∈B,M.y a i)=_ at H
  rw [Finset.prod_subtype (p:=fun x=>x∉B) (Finset.univ\B) (fun x=>by simp),M.prod] at H
  exact H

omit [DecidableEq I] in
theorem prod_common (M : Law A I) (B : Finset I) (a : A) (i : I)
    (h : ∀ j∈B,M.y a j=M.y a i) :
    (∏ j∈B,M.y a j)=(M.y a i)^B.card := by
  rw [Finset.prod_congr rfl h,Finset.prod_const]

/-- With an even number of tied active columns and total sign −1,
the outsider columns have an odd count of negative entries. -/
theorem neg_odd (M : Law A I) (B : Finset I) (a : A) (i : I) (hB : B.card%2=0)
    (hs : M.s= -1) (h : ∀ j∈B,M.y a j=M.y a i) :
    (negatives M B a).card%2=1 := by
  have H := factor_product M B a
  rw [prod_common M B a i h,outside_prod,hs] at H
  have hEven : (M.y a i)^B.card=1 := by
    rcases M.sign a i with h|h
    · rw [h,one_pow]
    · rw [h,neg_one_pow_eq_pow_mod_two,hB,pow_zero]
  rw [hEven,mul_one] at H
  have hOdd := (neg_one_pow_eq_neg_one_iff_odd (by decide : (-1:Int)≠1)).mp H
  exact Nat.odd_iff.mp hOdd

omit [DecidableEq I] in
private theorem sign_from_negative (M : Law A I) (a b : A) (i : I)
    (h : M.y a i= -1 ↔ M.y b i= -1) : M.y a i=M.y b i := by
  rcases M.sign a i with h₁|h₁ <;> rcases M.sign b i with h₂|h₂ <;>
    rw [h₁,h₂] at h ⊢ <;> (norm_num at h <;> norm_num)

/-- If the number of common active columns is odd, outsider signs
determine the whole row: the common sign is recovered from the product. -/
theorem outside_inj_odd (M : Law A I) (B : Finset I) (i : I) (hi : i∈B)
    (hB : B.card%2=1)
    (hc : ∀ a∈oddRows M,∀ j∈B,∀ k∈B,M.y a j=M.y a k) :
    Set.InjOn (negatives M B) ↑(oddRows M) := by
  intro a ha b hb he
  have hEq (j : I) (hj : j∉B) : M.y a j=M.y b j := by
    apply sign_from_negative
    have H := Finset.ext_iff.mp he (⟨j,hj⟩:Outside B)
    simpa only [negatives,Finset.mem_filter,Finset.mem_univ,true_and] using H
  have hp : (∏ j : Outside B,M.y a j.val)=∏ j : Outside B,M.y b j.val :=
    Finset.prod_congr rfl (fun j _=>hEq j.val j.property)
  have hpow (x : A) : (M.y x i)^B.card=M.y x i := by
    rcases M.sign x i with h|h
    · rw [h,one_pow]
    · rw [h,neg_one_pow_eq_pow_mod_two,hB,pow_one]
  have Ha := factor_product M B a
  have Hb := factor_product M B b
  rw [prod_common M B a i (fun j hj=>hc _ ha j hj i hi),hpow,hp] at Ha
  rw [prod_common M B b i (fun j hj=>hc _ hb j hj i hi),hpow] at Hb
  have hNon : (∏ j : Outside B,M.y b j.val)≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rcases M.sign b j.val with h|h <;> rw [h] <;> decide
  have hCommon := mul_left_cancel₀ hNon (Ha.trans Hb.symm)
  apply M.inj
  funext j
  by_cases hj : j∈B
  · rw [hc _ ha j hj i hi,hc _ hb j hj i hi,hCommon]
  · exact hEq j hj

/-- The exceptional all-negative outsider case can occur on at most
two distinct odd rows, one for each possible common active sign. -/
theorem all_negative_bound (M : Law A I) (B : Finset I) (i : I) (hi : i∈B)
    (hc : ∀ a∈oddRows M,∀ j∈B,∀ k∈B,M.y a j=M.y a k) :
    ((oddRows M).filter (fun a=>(negatives M B a).card=Fintype.card (Outside B))).card≤2 := by
  classical
  let Q := (oddRows M).filter (fun a=>(negatives M B a).card=Fintype.card (Outside B))
  let f (a : A) : Bool := decide (M.y a i=1)
  have hAll (a : A) (ha : a∈Q) (j : Outside B) : M.y a j.val= -1 := by
    have h := (Finset.mem_filter.mp ha).2
    have H : negatives M B a=Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ,h])
    have he : j∈negatives M B a := by rw [H]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp he).2
  have hInj : Set.InjOn f Q := by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).1
    have hb' := (Finset.mem_filter.mp hb).1
    have hI : M.y a i=M.y b i := by
      rcases M.sign a i with h|h <;> rcases M.sign b i with h'|h' <;>
        simp [f,h,h'] at he ⊢
    apply M.inj
    funext j
    by_cases hj : j∈B
    · rw [hc _ ha' j hj i hi,hc _ hb' j hj i hi,hI]
    · exact (hAll a ha ⟨j,hj⟩).trans (hAll b hb ⟨j,hj⟩).symm
  have h := Finset.card_le_card_of_injOn f (t:=Finset.univ) (fun _ _=>Finset.mem_univ _) hInj
  change Q.card≤2
  simpa only [Finset.card_univ,Fintype.card_bool] using h

/-- With odd active length, the number of odd rows with exactly k
outsider negatives is at most the corresponding binomial coefficient. -/
theorem count_odd_active (M : Law A I) (B : Finset I) (i : I) (hi : i∈B)
    (hB : B.card%2=1)
    (hc : ∀ a∈oddRows M,∀ j∈B,∀ k∈B,M.y a j=M.y a k) (k : Nat) :
    ((oddRows M).filter (fun a=>(negatives M B a).card=k)).card≤
      (Fintype.card (Outside B)).choose k := by
  classical
  let Q := (oddRows M).filter (fun a=>(negatives M B a).card=k)
  have hI : Set.InjOn (negatives M B) Q :=
    (outside_inj_odd M B i hi hB hc).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have H := Finset.card_le_card_of_injOn (negatives M B)
    (t:=(Finset.univ:Finset (Outside B)).powersetCard k)
    (fun a ha=>Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp ha).2⟩)
    hI
  rwa [Finset.card_powersetCard,Finset.card_univ] at H

#print axioms neg_odd
#print axioms count_odd_active
end Zaremsky.OutsideRows
