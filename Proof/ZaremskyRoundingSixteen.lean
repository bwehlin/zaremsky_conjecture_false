import ZaremskyRoundingScalars

namespace Zaremsky.RoundingSixteen
open scoped BigOperators
open Zaremsky.RoundingScalars

variable {I : Type*} [Fintype I]

def GoodRound (n : I → Nat) : Prop :=
  ∃ q : I → Int, (∑ i, q i)%2=0 ∧
    (∑ i, residue (n i) (q i)^2)≤192 ∧
    (∑ i, |residue (n i) (q i)|)≤96 ∧
    (∑ i, max (|residue (n i) (q i)|-(n i:Int)) 0)≤2

private theorem sum_update [DecidableEq I] (q : I → Int) (f : I → Int → Int)
    (i : I) (a : Int) :
    (∑ j, f j (Function.update q i a j)) = (∑ j, f j (q j))-f i (q i)+f i a := by
  have hi : i∈(Finset.univ : Finset I) := Finset.mem_univ _
  have h₁ := Finset.sum_erase_add Finset.univ (fun j => f j (Function.update q i a j)) hi
  have h₂ := Finset.sum_erase_add Finset.univ (fun j => f j (q j)) hi
  simp only [Function.update_self] at h₁
  have he : (∑ j ∈ (Finset.univ : Finset I).erase i, f j (Function.update q i a j)) =
      ∑ j ∈ (Finset.univ : Finset I).erase i, f j (q j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he] at h₁
  rw [← h₁,← h₂]
  ring

private theorem total_budget (n : I → Nat) (hn : ∑ i, n i=96)
    (hm : (∑ i, n i/2)≤16) : ∑ i, budget (n i)≤192 := by
  have hpoint (i : I) : n i%2+2*(n i/2)=n i := by omega
  have hsum : (∑ i, n i%2)+2*(∑ i, n i/2)=96 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    simpa only [hpoint] using hn
  have hs : (∑ i, ((n i%2 : Nat):Int))+2*(∑ i, ((n i/2 : Nat):Int))=96 := by exact_mod_cast hsum
  have hM : (∑ i, ((n i/2 : Nat):Int))≤16 := by exact_mod_cast hm
  unfold budget
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  omega

private theorem total_near (n : I → Nat) (hn : ∑ i, n i=96) :
    ∑ i, |r (n i)|≤96 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => near_dom (n i))
  have hn' : (∑ i, (n i:Int))=96 := by exact_mod_cast hn
  omega

private theorem total_square (n : I → Nat) :
    ∑ i, (r (n i))^2 ≤ ∑ i, budget (n i) :=
  Finset.sum_le_sum (fun i _ => near_budget (n i))

private theorem slack_nonneg (n : Nat) : 0≤budget n-r n^2 := sub_nonneg.mpr (near_budget n)

private theorem update_good (n : I → Nat) (hQ : (∑ i, near (n i))%2=1)
    (i : I) (hSq : (∑ j, r (n j)^2)+(residue (n i) (alt (n i)))^2-r (n i)^2≤192)
    (hAbs : (∑ j, |r (n j)|)+|residue (n i) (alt (n i))|-|r (n i)|≤96)
    (hOvershoot : |residue (n i) (alt (n i))|-(n i:Int)≤2) :
    GoodRound n := by
  classical
  let Q (i : I) := near (n i)
  let q := Function.update Q i (alt (n i))
  refine ⟨q,?_,?_,?_,?_⟩
  · have h := sum_update Q (fun _ x => x) i (alt (n i))
    change (∑ i, q i) = (∑ i, near (n i))-near (n i)+alt (n i) at h
    have hc := alt_odd (n i)
    omega
  · have h := sum_update Q (fun j x => (residue (n j) x)^2) i (alt (n i))
    change (∑ j, residue (n j) (q j)^2) =
        (∑ j,r (n j)^2)-r (n i)^2+residue (n i) (alt (n i))^2 at h
    omega
  · have h := sum_update Q (fun j x => |residue (n j) x|) i (alt (n i))
    change (∑ j, |residue (n j) (q j)|) =
        (∑ j,|r (n j)|)-|r (n i)|+|residue (n i) (alt (n i))| at h
    omega
  · have h := sum_update Q (fun j x => max (|residue (n j) x|-(n j:Int)) 0) i (alt (n i))
    have hx (j : I) : max (|residue (n j) (Q j)|-(n j:Int)) 0=0 :=
      max_eq_right (sub_nonpos.mpr (near_dom (n j)))
    simp only [hx,Finset.sum_const_zero,sub_zero,zero_add] at h
    change (∑ j, max (|residue (n j) (q j)|-(n j:Int)) 0) = _ at h
    rw [h]
    exact max_le hOvershoot (by decide)

private theorem update_dominated (n : I → Nat) (hn : ∑ j, n j=96)
    (hQ : (∑ i, near (n i))%2=1) (i : I)
    (hSq : (∑ j, r (n j)^2)+residue (n i) (alt (n i))^2-r (n i)^2≤192)
    (ha : |residue (n i) (alt (n i))|≤n i) : GoodRound n := by
  classical
  apply update_good n hQ i hSq _ (by omega)
  have hi : i∈(Finset.univ : Finset I) := Finset.mem_univ _
  have h := Finset.sum_erase_add Finset.univ (fun j => |r (n j)|) hi
  have h' := Finset.sum_erase_add Finset.univ (fun j => (n j:Int)) hi
  have hle := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => near_dom (n j))
  have hn' : (∑ i, (n i:Int))=96 := by exact_mod_cast hn
  change (∑ j ∈ Finset.univ.erase i, |r (n j)|)+|r (n i)|=(∑ j, |r (n j)|) at h
  change (∑ j ∈ Finset.univ.erase i, (n j:Int))+(n i:Int)=(∑ j, (n j:Int)) at h'
  omega

/-- The integer rounding behind the denominator-sixteen proof. A global
even carry can be arranged with square cost at most 192 and overshoot at
most two, unless the original square cost was at most 200. -/
theorem rounding (n : I → Nat) (hn : ∑ i, n i=96) (hm : (∑ i, n i/2)≤16) :
    (∑ i, (n i:Int)^2)≤200 ∨ GoodRound n := by
  classical
  have hB := total_budget n hn hm
  have hSq := total_square n
  have hAbs := total_near n hn
  let Q (i : I) := near (n i)
  by_cases hQ : (∑ i, Q i)%2=0
  · right
    refine ⟨Q,hQ,by change (∑ i, r (n i)^2)≤192; omega,hAbs,?_⟩
    have he (j : I) : max (|residue (n j) (Q j)|-(n j:Int)) 0=0 :=
      max_eq_right (sub_nonpos.mpr (near_dom (n j)))
    simp [he]
  have hQ : (∑ i, near (n i))%2=1 := by dsimp [Q] at hQ; omega
  by_cases h10 : ∃ i, 10≤n i
  · obtain ⟨i,hi⟩ := h10
    obtain ⟨hb,ha⟩ := alt_large (n i) hi
    have H := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => near_budget (n j))
    have a := Finset.sum_erase_add Finset.univ (fun j => r (n j)^2) (Finset.mem_univ i)
    have b := Finset.sum_erase_add Finset.univ (fun j => budget (n j)) (Finset.mem_univ i)
    change (∑ j ∈ Finset.univ.erase i, r (n j)^2)+r (n i)^2=(∑ j, r (n j)^2) at a
    change (∑ j ∈ Finset.univ.erase i, budget (n j))+budget (n i)=(∑ j,budget (n j)) at b
    exact Or.inr (update_dominated n hn hQ i (by omega) ha)
  have h9 (i : I) : n i≤9 := by
    by_contra! hn'
    exact h10 ⟨i,hn'⟩
  by_cases h4 : ∃ i, n i=4
  · obtain ⟨i,hi⟩ := h4
    have hr : residue (n i) (alt (n i))^2 = r (n i)^2 := by rw [hi]; decide
    have ha : |residue (n i) (alt (n i))|≤n i := by rw [hi]; decide
    exact Or.inr (update_dominated n hn hQ i (by omega) ha)
  let A := Finset.univ.filter (fun i => 5≤n i)
  have hA : (∑ i, near (n i))=(A.card:Int) := by
    have he (i : I) : near (n i)=(if 5≤n i then 1 else 0) := by
      unfold near
      have h := h9 i
      have h4 : n i≠4 := fun hh => h4 ⟨i,hh⟩
      split <;> omega
    simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,A]
  have hOdd : A.card%2=1 := by rw [hA] at hQ; omega
  let S (i : I) := budget (n i)-r (n i)^2
  have hS : (∑ i, S i) = (∑ i,budget (n i)) - ∑ i,r (n i)^2 := by
    simp only [S,Finset.sum_sub_distrib]
  by_cases hm3 : 3≤A.card
  · right
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image A S (Finset.card_pos.mp (by omega))
    have H := Finset.sum_le_sum (s:=A) (fun j hj => hmin j hj)
    rw [Finset.sum_const,nsmul_eq_mul] at H
    have hNon := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun j _ _ => slack_nonneg (n j))
    have hmul := mul_le_mul_of_nonneg_right (show (2:Int)≤A.card by exact_mod_cast (by omega : 2≤A.card))
      (slack_nonneg (n i))
    have h5 := (Finset.mem_filter.mp hi).2
    obtain ⟨hcost,hdom⟩ := alt_mid (n i) h5 (h9 i)
    have hNon' : (∑ j ∈ A, S j) ≤ ∑ j,S j := hNon
    have hmul' : 2*S i≤(A.card:Int)*S i := hmul
    have hcost' : residue (n i) (alt (n i))^2-r (n i)^2 ≤ 2*S i := hcost
    exact update_dominated n hn hQ i (by omega) hdom
  have hOne : A.card=1 := by omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hOne
  have himem : i∈A := hi.symm ▸ Finset.mem_singleton_self i
  have h5 : 5≤n i := (Finset.mem_filter.mp himem).2
  have hLow (j : I) (hj : j≠i) : n j≤3 := by
    have hNot : j∉A := by simp [hi,hj]
    have h : n j≠4 := fun hh => h4 ⟨j,hh⟩
    by_contra! H
    exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  by_cases h5' : n i=5
  · left
    have h := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j hj =>
      small_budget (n j) (hLow j (Finset.mem_erase.mp hj).1))
    have hA := Finset.sum_erase_add Finset.univ (fun j => (n j:Int)^2) (Finset.mem_univ i)
    have hC := Finset.sum_erase_add Finset.univ (fun j => budget (n j)) (Finset.mem_univ i)
    have hE : (n i:Int)^2=budget (n i)+8 := by rw [h5']; decide
    change (∑ j ∈ Finset.univ.erase i, (n j:Int)^2)+(n i:Int)^2=(∑ j,(n j:Int)^2) at hA
    change (∑ j ∈ Finset.univ.erase i, budget (n j))+budget (n i)=(∑ j,budget (n j)) at hC
    omega
  have h6 : 6≤n i := by omega
  by_cases h3 : ∃ j, n j=3
  · right
    obtain ⟨j,hj⟩ := h3
    have hji : j≠i := by intro hh; rw [hh] at hj; omega
    obtain ⟨hSlack,hAbsSlack⟩ := near_slack_large (n i) h6 (h9 i)
    have hL : S i≤∑ j,S j :=
      Finset.single_le_sum (fun j _ => slack_nonneg (n j)) (Finset.mem_univ _)
    have hcost : residue (n j) (alt (n j))^2-r (n j)^2=16 := by rw [hj]; decide
    have hcost' : |residue (n j) (alt (n j))|-|r (n j)|=2 := by rw [hj]; decide
    have hovershoot : |residue (n j) (alt (n j))|-(n j:Int)=2 := by rw [hj]; decide
    have hT := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _ => near_dom (n j))
    have h₁ := Finset.sum_erase_add Finset.univ (fun j => |r (n j)|) (Finset.mem_univ i)
    have h₂ := Finset.sum_erase_add Finset.univ (fun j => (n j:Int)) (Finset.mem_univ i)
    have hn' : (∑ i, (n i:Int))=96 := by exact_mod_cast hn
    change (∑ j ∈ Finset.univ.erase i, |r (n j)|)+|r (n i)|=(∑ j, |r (n j)|) at h₁
    change (∑ j ∈ Finset.univ.erase i, (n j:Int))+(n i:Int)=(∑ j, (n j:Int)) at h₂
    exact update_good n hQ j (by change 20≤S i at hSlack; omega) (by omega) (by omega)
  have hSmall (j : I) (hj : j≠i) : n j≤2 := by
    have h := hLow j hj
    have h' : n j≠3 := fun he => h3 ⟨j,he⟩
    omega
  obtain ⟨hCarry,hRes,hDom⟩ := even_large (n i) h6 (h9 i)
  let q₀ : Int := if n i=9 then 2 else 0
  let q : I → Int := Function.update (fun _ => 0) i q₀
  have hDom' (j : I) : |residue (n j) (q j)|≤n j := by
    by_cases h : j=i
    · subst j
      simpa only [q,Function.update_self] using hDom
    · simp [q,Function.update_of_ne h,residue]
  right
  refine ⟨q,?_,?_,?_,?_⟩
  · have h := sum_update (fun _ : I => 0) (fun _ x => x) i q₀
    simp only [Finset.sum_const_zero,sub_zero,zero_add] at h
    change (∑ i, q i)=q₀ at h
    rw [h]
    exact hCarry
  · have h := sum_update (fun _ : I => 0) (fun j x => (residue (n j) x)^2) i q₀
    have h0 (j : I) : residue (n j) 0=(n j:Int) := by simp [residue]
    simp only [h0] at h
    change (∑ j, residue (n j) (q j)^2) =
        (∑ j, (n j:Int)^2)-(n i:Int)^2+residue (n i) q₀^2 at h
    have hres : residue (n i) q₀^2≤64 := hRes
    have hSmall' : (∑ j ∈ Finset.univ.erase i, (n j:Int)^2) =
        ∑ j ∈ Finset.univ.erase i, (((n j%2 : Nat):Int)+4*((n j/2 : Nat):Int)) :=
      Finset.sum_congr rfl (fun j hj => small_square (n j) (hSmall j (Finset.mem_erase.mp hj).1))
    have hs0 := Finset.sum_erase_add Finset.univ (fun j => (n j:Int)^2) (Finset.mem_univ i)
    have hs1 := Finset.sum_erase_add Finset.univ (fun j => ((n j%2 : Nat):Int)) (Finset.mem_univ i)
    have hs2 := Finset.sum_erase_add Finset.univ (fun j => ((n j/2 : Nat):Int)) (Finset.mem_univ i)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hSmall'
    have hsum : (∑ i, n i%2)+2*(∑ i, n i/2)=96 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      have hEq (i : I) : n i%2+2*(n i/2)=n i := by omega
      simpa only [hEq] using hn
    have hsum' : (∑ i, ((n i%2 : Nat):Int))+2*(∑ i, ((n i/2 : Nat):Int))=96 := by exact_mod_cast hsum
    have hm' : (∑ i, ((n i/2 : Nat):Int))≤16 := by exact_mod_cast hm
    change (∑ j ∈ Finset.univ.erase i, (n j:Int)^2)+(n i:Int)^2=(∑ j,(n j:Int)^2) at hs0
    change (∑ j ∈ Finset.univ.erase i, ((n j%2:Nat):Int))+((n i%2:Nat):Int)=(∑ j,((n j%2:Nat):Int)) at hs1
    change (∑ j ∈ Finset.univ.erase i, ((n j/2:Nat):Int))+((n i/2:Nat):Int)=(∑ j,((n j/2:Nat):Int)) at hs2
    change (∑ j ∈ Finset.univ.erase i, (n j:Int)^2) =
      (∑ j ∈ Finset.univ.erase i, ((n j%2:Nat):Int)) + 4*(∑ j ∈ Finset.univ.erase i, ((n j/2:Nat):Int)) at hSmall'
    have hr : 0≤((n i%2:Nat):Int) := Int.natCast_nonneg _
    have hb : (3:Int)≤ ((n i/2:Nat):Int) := by omega
    omega
  · have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hDom' j)
    have hn' : (∑ i, (n i:Int))=96 := by exact_mod_cast hn
    omega
  · have he (j : I) : max (|residue (n j) (q j)|-(n j:Int)) 0=0 :=
      max_eq_right (sub_nonpos.mpr (hDom' j))
    simp [he]

#print axioms rounding
end Zaremsky.RoundingSixteen
