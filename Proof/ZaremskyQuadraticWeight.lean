import ZaremskyCubicSlices
import Mathlib.GroupTheory.Index

namespace Zaremsky.QuadraticWeight
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.QuadraticWalsh Zaremsky.QuadraticPolar
open Zaremsky.CubicSlices

variable {W : Type*} [AddCommGroup W] [Fintype W]

def weight (q : W → Bit) : Nat := (Finset.univ.filter (fun x => q x = 1)).card

theorem bias_eq (q : W → Bit) :
    transform q 0 = (Fintype.card W : Int) - 2*(weight q : Int) := by
  unfold transform
  have h (b : Bit) : phase (b+0) = 1-2*(if b=1 then (1:Int) else 0) := by
    revert b
    decide
  simp only [AddMonoidHom.zero_apply,h,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ]
  rfl

theorem radical_card_eq (B : W →+ (W →+ Bit)) :
    Nat.card B.ker = (radical B).card := by
  classical
  let : Fintype B.ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [radical,AddMonoidHom.mem_ker]

theorem bias_power (n : Nat) (hn : Fintype.card W = 2^n) (q : W → Bit)
    (hq : hasPolar q) (hp : 0 < transform q 0) :
    ∃ j : Nat, transform q 0 = (2:Int)^j := by
  classical
  obtain ⟨B,hB⟩ := hq
  have he := square_dichotomy q B hB hp (0 : W →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true,hn,Nat.cast_pow,Nat.cast_ofNat] at he
  have hd : (radical B).card ∣ 2^n := by
    rw [← radical_card_eq,← hn,← Nat.card_eq_fintype_card]
    exact ⟨B.ker.index,B.ker.card_mul_index.symm⟩
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
  rw [hr,Nat.cast_pow,Nat.cast_ofNat,← pow_add] at he
  let s := transform q (0 : W →+ Bit)
  have hh : s.toNat^2 = 2^(n+r) := by
    exact_mod_cast (show ((s.toNat:Int)^2) = (2:Int)^(n+r) by
      rw [Int.toNat_of_nonneg hp.le]
      exact he)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    (show s.toNat ∣ 2^(n+r) from ⟨s.toNat, by rw [← hh,pow_two]⟩)
  refine ⟨j,?_⟩
  have h := congrArg (fun z : Nat => (z:Int)) hj
  have hs : (s.toNat : Int) = s := Int.toNat_of_nonneg hp.le
  change s = _
  simpa only [hs,Nat.cast_pow,Nat.cast_ofNat] using h

/-- A nonzero quadratic on a binary space either has minimum weight
or pays a surplus of at least one eighth of the space. -/
theorem weight_gap (n : Nat) (hn : Fintype.card W = 2^n) (q : W → Bit)
    (hq : degree 2 q) (hpos : 0 < weight q) :
    4*weight q = Fintype.card W ∨ 3*Fintype.card W ≤ 8*weight q := by
  have ha := bias_eq q
  by_cases hp : 0 < transform q (0 : W →+ Bit)
  · obtain ⟨j,hj⟩ := bias_power n hn q (polar_of_degree_two hq) hp
    have Hn : (Fintype.card W : Int) = (2:Int)^n := by exact_mod_cast hn
    have Hj : j < n := by
      by_contra! h
      have hl : (2:Int)^n ≤ (2:Int)^j := pow_le_pow_right₀ (by decide) h
      omega
    by_cases ht : n = j+1
    · left
      have he : (2:Int)^n = (2:Int)^j*2 := by rw [ht,pow_succ]
      omega
    · right
      have he : (2:Int)^j * 4 ≤ (2:Int)^n := by
        have hs : (2:Int)^(j+2) ≤ (2:Int)^n := pow_le_pow_right₀ (by decide) (by omega)
        rw [pow_add] at hs
        exact hs
      omega
  · right
    omega

/-- A minimum-weight slice occupies exactly one coset of its radical. -/
theorem min_coset (q : W → Bit) (B : W →+ (W →+ Bit))
    (hB : ∀ x t, B t x = q (x+t) + q x + q t + q 0)
    (hm : 4 * weight q = Fintype.card W) :
    ∃ a : W, q a = 1 ∧ (∀ x, q x = 1 ↔ x-a ∈ B.ker) ∧ B.ker.index = 4 := by
  classical
  have hN : 0 < Fintype.card W := Fintype.card_pos
  have hp : 0 < transform q (0 : W →+ Bit) := by have h := bias_eq q; omega
  have he := square_dichotomy q B hB hp (0 : W →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true] at he
  have hR : (radical B).card = weight q := by
    have h := bias_eq q
    have h' : (Fintype.card W : Int) = 4*(weight q : Int) := by exact_mod_cast hm.symm
    have hs : transform q (0 : W →+ Bit) = 2*(weight q:Int) := by omega
    rw [hs,h',show (2*(weight q:Int))^2 = (4*(weight q:Int))*(weight q:Int) by ring] at he
    have hne : 4*(weight q:Int) ≠ 0 := by omega
    exact_mod_cast (mul_left_cancel₀ hne he).symm
  have hv : 0 < weight q := by omega
  have hne : (Finset.univ.filter (fun x => q x = 1)).Nonempty :=
    Finset.card_pos.mp hv
  obtain ⟨a,ha⟩ := hne
  have ha' : q a = 1 := (Finset.mem_filter.mp ha).2
  have hp' := radical_phase_trivial q B hB hp
  have hinv (t : W) (ht : t ∈ B.ker) : q (a+t) = 1 := by
    have hz : B t = 0 := ht
    have hb := hB a t
    have hqt := hp' t (by simp [radical,hz])
    rw [hz,AddMonoidHom.zero_apply,ha',hqt] at hb
    have h (x y : Bit) : 0 = x+1+y+y → x=1 := by revert x y; decide
    exact h _ _ hb
  let T := radical B |>.map (Equiv.addLeft a).toEmbedding
  have hT (x : W) : x ∈ T ↔ x-a ∈ B.ker := by
    simp only [T,Finset.mem_map,Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨t,ht,rfl⟩
      have ht' : B t = 0 := by simpa [radical] using ht
      change a+t-a ∈ B.ker
      simpa only [add_sub_cancel_left] using (show t ∈ B.ker from ht')
    · intro hx
      refine ⟨x-a, by simpa [radical, AddMonoidHom.mem_ker] using hx,?_⟩
      change a + (x-a) = x
      rw [add_comm,sub_add_cancel]
  have sub : T ⊆ Finset.univ.filter (fun x => q x = 1) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    have hh := hinv _ ((hT x).mp hx)
    rwa [add_comm,sub_add_cancel] at hh
  have hE : T = Finset.univ.filter (fun x => q x = 1) := by
    apply Finset.eq_of_subset_of_card_le sub
    change weight q ≤ T.card
    rw [Finset.card_map,hR]
  refine ⟨a,ha',fun x => ?_,?_⟩
  · rw [← hT,hE]
    simp
  · have hi := B.ker.card_mul_index
    rw [radical_card_eq,hR,Nat.card_eq_fintype_card,← hm] at hi
    exact Nat.eq_of_mul_eq_mul_left hv (hi.trans (Nat.mul_comm _ _))

#print axioms weight_gap
#print axioms min_coset
end Zaremsky.QuadraticWeight
