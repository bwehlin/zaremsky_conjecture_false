import ZaremskyTradeTypes
import ZaremskyQuarterSixBridge
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Zaremsky.QuarterTrade
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.VolumeForms Zaremsky.ShortTrade

theorem phase_sign (a : Bit) : phase a = 1 ∨ phase a = -1 := by revert a; decide

theorem phase_add (a b : Bit) : phase (a+b)=phase a*phase b := by revert a b; decide

private theorem neg_abs (w : Int) (h : w≤0) : (w.natAbs : Int) = -w := by
  simpa only [Int.natAbs_neg] using Int.natAbs_of_nonneg (Int.neg_nonneg_of_nonpos h)

theorem phase_val (a : Bit) : phase a = 1-2*(a.val : Int) := by revert a; decide

/-- The positive pair's two projected lists must coincide. Their projected
coordinate moments agree, and the recovered outside signs have bounded
singleton and distinct triple moments and fixed product. -/
theorem lists_equal {n : Nat} {I : Type*} [Fintype I]
    (P N : Cube n → Int) (hP : ∀ x,0≤P x) (hN : ∀ x,0≤N x)
    (hmass : (∑ x, (P x+N x))≤10) (hm : Moments (P-N))
    (b : I → Bit) (a : I → Cube n →ₗ[Bit] Bit)
    (hi : Fintype.card I % 2=1)
    (h1 : ∀ i, (∑ x, (P x+N x)*phase (b i+a i x)).natAbs≤2)
    (h3 : ∀ i j k, i≠j → i≠k → j≠k →
      (∑ x, (P x+N x)*phase (b i+b j+b k+(a i+a j+a k) x)).natAbs≤2)
    (hs : ∃ e : Bit, ∀ x, 0<P x+N x → (∑ i, (b i+a i x))=e) :
    P=N := by
  classical
  by_contra hn
  have hd : ∃ x, (P-N) x≠0 := by
    by_contra! hh
    apply hn
    funext x
    exact sub_eq_zero.mp (hh x)
  have habs (x : Cube n) : ((P x-N x).natAbs : Int)≤P x+N x := by
    if h : 0≤P x-N x then rw [Int.natAbs_of_nonneg h]; linarith [hN x]
    else
      rw [neg_abs _ (by omega)]
      linarith [hP x]
  have hv : variation (P-N)≤10 := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => habs x)
    apply Int.ofNat_le.mp
    rw [variation,Nat.cast_sum]
    exact h.trans hmass
  obtain ⟨o,H,i,e,hH,he,hh⟩ := short_trade (P-N) hm hd hv
  let S : Finset (Cube n) := Finset.univ.filter (fun x => x-o∈H)
  have hS (x : Cube n) : x∈S ↔ x-o∈H := by simp [S]
  letI : Fintype H := Fintype.ofFinite _
  have hcardH : Fintype.card H=8 := (Nat.card_eq_fintype_card.trans rfl).symm.trans hH
  have hCard : S.card=8 := by
    let eq : H ≃ {x // x∈S} :=
      ⟨fun z => ⟨o+z.val,(hS _).mpr (by
          rw [add_comm,add_sub_cancel_right]
          exact z.property)⟩,
       fun x => ⟨x.val-o,(hS _).mp x.property⟩,
       fun z => Subtype.ext (by simp [add_comm]),fun x => Subtype.ext (by simp [add_comm])⟩
    have h := Fintype.card_congr eq
    rw [Fintype.card_coe,hcardH] at h
    exact h.symm
  have hPos (x : Cube n) (hx : x∈S) : 1≤P x+N x := by
    have hp := hh x
    rw [if_pos ((hS x).mp hx)] at hp
    have hz := habs x
    change P x-N x=_ at hp
    obtain ⟨v,hv⟩ : ∃ v : Trip, P x-N x=e*topPhase v := ⟨_,hp⟩
    rw [hv] at hz
    rcases he with h|h <;> rcases topPhase_sign v with h'|h' <;>
      norm_num [h,h'] at hz <;> exact hz
  have hConst (z : Bit) (t : Cube n →ₗ[Bit] Bit) (ht : t.comp H.subtype=0) :
      ¬ (∑ x, (P x+N x)*phase (z+t x)).natAbs≤2 := by
    intro hcontra
    let a₀ := phase (z+t o)
    have hconst (x : Cube n) (hx : x∈S) : phase (z+t x)=a₀ := by
      let u : H := ⟨x-o,(hS _).mp hx⟩
      have hz := LinearMap.congr_fun ht u
      change t (x-o)=0 at hz
      rw [map_sub,sub_eq_zero] at hz
      rw [hz]
    have hpoint (x : Cube n) :
        2*(if x∈S then (1:Int) else 0)-(P x+N x) ≤ a₀*((P x+N x)*phase (z+t x)) := by
      have hnn : 0≤P x+N x := add_nonneg (hP _) (hN _)
      by_cases hx : x∈S
      · have hpos := hPos x hx
        rw [if_pos hx,hconst x hx]
        rcases phase_sign (z+t o) with h|h <;> dsimp [a₀] <;> rw [h] <;> linarith
      · rw [if_neg hx]
        rcases phase_sign (z+t o) with h|h <;> rcases phase_sign (z+t x) with hk|hk <;>
          dsimp [a₀] <;> rw [h,hk] <;> linarith
    have hz := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => hpoint x)
    have hct : (∑ x : Cube n, if x∈S then (1:Int) else 0)=8 := by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
      simp [hCard]
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,hct] at hz
    have hb (w : Int) (h : w.natAbs≤2) : -2≤w ∧ w≤2 := by
      by_cases ht : 0≤w
      · have he := Int.natAbs_of_nonneg ht; omega
      · have he := neg_abs _ (show w≤0 by omega); omega
    have hw := hb _ hcontra
    rcases phase_sign (z+t o) with h|h <;> dsimp [a₀] at hz <;> rw [h] at hz <;> omega
  let T := H →ₗ[Bit] Bit
  letI : Finite T := Finite.of_injective
    (fun f : T => (f : H → Bit)) (fun _ _ e => LinearMap.ext (congrFun e))
  letI : Fintype T := Fintype.ofFinite _
  have h8 : Fintype.card T = 8 := by
    rw [Module.card_eq_pow_finrank (K:=Bit) (V:=T)]
    change (Fintype.card Bit)^Module.finrank Bit (Module.Dual Bit H)=8
    rw [Subspace.dual_finrank_eq,←Module.card_eq_pow_finrank (V:=H),hcardH]
  let d (j : I) : T := (a j).comp H.subtype
  have hne (j : I) : d j≠0 := fun h => hConst (b j) (a j) h (h1 j)
  have htri (j k l : I) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
      d j+d k+d l≠0 := by
    intro he
    apply hConst (b j+b k+b l) (a j+a k+a l) _ (h3 j k l hjk hjl hkl)
    simpa only [LinearMap.add_comp] using he
  obtain ⟨β,hβ⟩ := hs
  have hsum : (∑ j, d j)=0 := by
    ext z
    have hflat : o+z.val∈S := (hS _).mpr (by rw [add_comm,add_sub_cancel_right]; exact z.property)
    have ho : o∈S := (hS _).mpr (by simp)
    have hs₁ := hβ (o+z.val) (by have := hPos _ hflat; omega)
    have hs₂ := hβ o (by have := hPos _ ho; omega)
    simp only [map_add,←add_assoc,Finset.sum_add_distrib] at hs₁ hs₂
    change (∑ j, d j) z=0
    rw [LinearMap.sum_apply]
    change (∑ j, a j z.val)=0
    rw [hs₂] at hs₁
    exact add_eq_left.mp hs₁
  exact TradeTypes.odd_sum_impossible d hi h8 hne htri hsum

#print axioms lists_equal
end Zaremsky.QuarterTrade
