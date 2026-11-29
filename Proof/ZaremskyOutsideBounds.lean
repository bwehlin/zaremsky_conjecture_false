import ZaremskyOutsideRows

namespace Zaremsky.OutsideBounds
open scoped BigOperators
open Zaremsky.EighthGoodPair Zaremsky.EighthCondense Zaremsky.OutsideTriple
open Zaremsky.OutsideRows

def polynomial (n k : Nat) : Int :=
  let v : Int := (n:Int)-2*(k:Int)
  v^3-(3*(n:Int)-2)*v

theorem bound9 (k : Nat) (hk : k≤9) (ho : k%2=1) :
    -48-(if k=9 then 456 else 0)≤polynomial 9 k := by
  interval_cases k <;> norm_num [polynomial] at *

theorem bound11 (k : Nat) (hk : k≤11) (ho : k%2=1) :
    -126-(if k=11 then 864 else 0)≤polynomial 11 k := by
  interval_cases k <;> norm_num [polynomial] at *

theorem bound10 (k : Nat) (hk : k≤10) :
    -48-(if k=9 then 240 else 0)-(if k=10 then 672 else 0)≤polynomial 10 k := by
  interval_cases k <;> norm_num [polynomial] at *

private theorem sum_bound {A : Type*} (S : Finset A) (f : A→Int)
    (q₁ q₂ : A→Prop) [DecidablePred q₁] [DecidablePred q₂]
    (v d₁ d₂ : Int) (h : ∀ a∈S,v-(if q₁ a then d₁ else 0)-(if q₂ a then d₂ else 0)≤f a) :
    (S.card:Int)*v-((S.filter q₁).card:Int)*d₁-((S.filter q₂).card:Int)*d₂≤∑ a∈S,f a := by
  have H := Finset.sum_le_sum h
  simpa only [Finset.sum_sub_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] using H

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]

/-- With four, five, or six active good sites consuming all the
half-paired mass, the outsider triple moment is impossible. -/
theorem impossible (M : Law A I) (B : Finset I) (hI : Fintype.card I=15)
    (hB : B.card=4 ∨ B.card=5 ∨ B.card=6)
    (hGood : ∀ i∈B,∀ j∈B,i≠j → M.good i j)
    (hMass : (∑ a,M.n a/2)=B.card) : False := by
  classical
  obtain ⟨hC,hSign,hCommon,hMoment⟩ := condense M B (by omega) hGood hMass
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<B.card by omega)
  let F (a : A) := triple (fun k : Outside B=>M.y a k.val)
  let d (a : A) := (negatives M B a).card
  let n := Fintype.card (Outside B)
  let S := oddRows M
  have hN : n+B.card=15 := by
    have h₁ := Fintype.card_subtype_compl (fun i=>i∈B)
    rw [Fintype.card_coe,hI] at h₁
    have h₂ := Finset.card_le_univ B
    change B.card≤Fintype.card I at h₂
    rw [hI] at h₂
    change n=15-B.card at h₁
    omega
  have hD (a : A) : d a≤n := neg_le M B a
  have hPoly (a : A) : F a=polynomial n (d a) := by
    have h := scalar (fun j : Outside B=>M.y a j.val) (fun j=>M.sign a j.val)
    rw [outside_sum] at h
    exact h
  have hEx : (S.filter (fun a=>d a=n)).card≤2 := all_negative_bound M B i hi hCommon
  change S.card+2*B.card=48 at hC
  change (∑ a∈S,F a)= -2*(B.card:Int)*(n:Int)*(n-1)*(n-2) at hMoment
  rcases hB with hB|hB|hB
  · have hn : n=11 := by omega
    have hCard : S.card=40 := by omega
    have hLower (a : A) (ha : a∈S) :
        -126-(if d a=n then 864 else 0)-(if False then 0 else 0)≤F a := by
      have hOdd := neg_odd M B a i (by rw [hB]) hSign (fun j hj=>hCommon a ha j hj i hi)
      have hU := hD a
      change d a%2=1 at hOdd
      rw [hPoly,hn] at *
      simpa only [if_false,sub_zero] using bound11 (d a) hU hOdd
    have H := sum_bound S F (fun a=>d a=n) (fun _=>False) (-126) 864 0 hLower
    rw [hMoment,hCard,hB,hn] at H
    try rw [hn] at hEx
    norm_num at H
    omega
  · have hn : n=10 := by omega
    have hCard : S.card=38 := by omega
    have h₉ := count_odd_active M B i hi (by rw [hB]) hCommon 9
    have h₁₀ := count_odd_active M B i hi (by rw [hB]) hCommon 10
    change (S.filter (fun a=>d a=9)).card≤n.choose 9 at h₉
    change (S.filter (fun a=>d a=10)).card≤n.choose 10 at h₁₀
    rw [hn] at h₉ h₁₀
    have ha₉ : (S.filter (fun a=>d a=9)).card≤10 := h₉
    have ha₁₀ : (S.filter (fun a=>d a=10)).card≤1 := h₁₀
    have hLower (a : A) (_ : a∈S) :
        -48-(if d a=9 then 240 else 0)-(if d a=10 then 672 else 0)≤F a := by
      rw [hPoly,hn]
      exact bound10 (d a) ((hD a).trans_eq hn)
    have H := sum_bound S F (fun a=>d a=9) (fun a=>d a=10) (-48) 240 672 hLower
    rw [hMoment,hCard,hB,hn] at H
    try rw [hn] at hEx
    norm_num at H
    omega
  · have hn : n=9 := by omega
    have hCard : S.card=36 := by omega
    have hLower (a : A) (ha : a∈S) :
        -48-(if d a=n then 456 else 0)-(if False then 0 else 0)≤F a := by
      have hOdd := neg_odd M B a i (by rw [hB]) hSign (fun j hj=>hCommon a ha j hj i hi)
      have hU := hD a
      change d a%2=1 at hOdd
      rw [hPoly,hn] at *
      simpa only [if_false,sub_zero] using bound9 (d a) hU hOdd
    have H := sum_bound S F (fun a=>d a=n) (fun _=>False) (-48) 456 0 hLower
    rw [hMoment,hCard,hB,hn] at H
    try rw [hn] at hEx
    norm_num at H
    omega

#print axioms impossible
end Zaremsky.OutsideBounds
