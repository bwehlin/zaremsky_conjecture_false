import ZaremskyShortTradeRigidity

namespace Zaremsky.TradeTypes
open scoped BigOperators
open Zaremsky.AffineBaseline

variable {I U : Type*} [Fintype I] [Fintype U] [AddCommGroup U] [Module Bit U]

omit [AddCommGroup U] [Module Bit U] in
private theorem group_sum (v : I → U) [DecidableEq U] {G : Type*} [AddCommMonoid G]
    (f : U → G) :
    (∑ x : U, ((Finset.univ.filter (fun i => v i=x)).card) • f x) = ∑ i : I, f (v i) := by
  classical
  have h (x : U) : ((Finset.univ.filter (fun i => v i=x)).card) • f x =
      ∑ i : I, if v i=x then f x else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const]
  simp only [h]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- Thirteen nonzero tests on a three-flat cannot have zero total
direction while avoiding all zero distinct triple tests. -/
theorem odd_sum_impossible (v : I → U) (hI : Fintype.card I%2=1) (hU : Fintype.card U=8)
    (h0 : ∀ i, v i≠0)
    (h3 : ∀ i j k, i≠j → i≠k → j≠k → v i+v j+v k≠0)
    (hs : (∑ i,v i)=0) : False := by
  classical
  let m (x : U) := (Finset.univ.filter (fun i => v i=x)).card
  let S := (Finset.univ : Finset U).filter (fun x => m x%2=1)
  have hm : (∑ x,m x)=Fintype.card I := by
    simpa only [m,nsmul_eq_mul,mul_one,Finset.sum_const,Finset.card_univ,Nat.cast_id]
      using group_sum v (fun _ => (1:Nat))
  have hS (x : U) : x∈S ↔ m x%2=1 := by simp [S]
  have hOdd : S.card%2=1 := by
    have he (x : U) : (m x : Bit)=(if m x%2=1 then 1 else 0) := by
      have h (k : Nat) : ((m x : Nat):Bit)=(k:Nat) ↔ m x%2=k%2 :=
        ZMod.natCast_eq_natCast_iff' _ _ 2
      by_cases hh : m x%2=1
      · exact (ite_eq_left hh).symm ▸ (h 1).mpr hh
      · exact (ite_eq_right hh).symm ▸ (h 0).mpr (by omega)
    have H : (S.card:Bit)=Fintype.card I := by
      have hc := congrArg (fun k : Nat => (k:Bit)) hm
      rw [Nat.cast_sum] at hc
      simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
      exact hc
    have HH := (ZMod.natCast_eq_natCast_iff' _ _ 2).mp H
    omega
  have h0S : ∀ x∈S, x≠0 := by
    intro x hx
    have he := (hS x).mp hx
    have hc : 0<m x := by omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
    rw [(Finset.mem_filter.mp hi).2.symm]
    exact h0 i
  have hSum : (∑ x ∈ S,x)=0 := by
    have hh := group_sum v id
    change (∑ x, m x • x)=(∑ i, v i) at hh
    have he (x : U) : m x • x=(if m x%2=1 then x else 0) := by
      rw [← Nat.cast_smul_eq_nsmul Bit]
      by_cases h : m x%2=1
      · have hc : (m x:Bit)=1 := (ZMod.natCast_eq_natCast_iff' _ 1 2).mpr h
        simp [h,hc]
      · have hc : (m x:Bit)=0 := (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr (by omega)
        simp [h,hc]
    simpa only [hs,he,← Finset.sum_filter] using hh
  have hHit (x : U) (hx : x∈S) : ∃ i, v i=x := by
    have hh := (hS x).mp hx
    have hc : 0<m x := by omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hc
    exact ⟨i,(Finset.mem_filter.mp hi).2⟩
  have h3S (a b c : U) (ha : a∈S) (hb : b∈S) (hc : c∈S)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : a+b+c≠0 := by
    obtain ⟨i,hi⟩ := hHit a ha
    obtain ⟨j,hj⟩ := hHit b hb
    obtain ⟨k,hk⟩ := hHit c hc
    have hne (i j : I) (a b : U) (hi : v i=a) (hj : v j=b) (hab : a≠b) : i≠j :=
      fun h => hab (hi.symm.trans (h ▸ hj))
    simpa only [hi,hj,hk] using h3 i j k (hne i j a b hi hj hab)
      (hne i k a c hi hk hac) (hne j k b c hj hk hbc)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<S.card by omega)
  let e := Equiv.addLeft a
  have hd : Disjoint S (S.map e.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro c hc hm
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp hm
    change a+b=c at he
    have hab : a≠b := by
      intro h
      rw [← h,CubicNormalForm.binary_add_self] at he
      exact h0S c hc he.symm
    have hac : a≠c := by
      intro h
      rw [← h,add_eq_left] at he
      exact h0S b hb he
    have hbc : b≠c := by
      intro h
      rw [← h,add_eq_right] at he
      exact h0S a ha he
    apply h3S a b c ha hb hc hab hac hbc
    rw [he,CubicNormalForm.binary_add_self]
  have hMax := Finset.card_le_univ (S ∪ S.map e.toEmbedding)
  rw [Finset.card_union_of_disjoint hd,Finset.card_map,hU] at hMax
  have hCard : S.card=1 ∨ S.card=3 := by omega
  rcases hCard with h|h
  · obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h
    rw [hb,Finset.sum_singleton] at hSum
    exact h0S b (by simp [hb]) hSum
  · obtain ⟨b,c,d,hbc,hbd,hcd,hS3⟩ := Finset.card_eq_three.mp h
    rw [hS3,Finset.sum_insert (by simp [hbc,hbd]),Finset.sum_insert (by simp [hcd]),Finset.sum_singleton]
      at hSum
    apply h3S b c d (by simp [hS3]) (by simp [hS3]) (by simp [hS3]) hbc hbd hcd
    rwa [add_assoc]

#print axioms odd_sum_impossible
end Zaremsky.TradeTypes
