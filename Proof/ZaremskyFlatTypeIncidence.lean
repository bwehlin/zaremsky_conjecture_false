import ZaremskyFlatTypeCounts

namespace Zaremsky.FlatTypeIncidence
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatTypeCounts Zaremsky.TernaryModel

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {G : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G]

omit [Module Bit G] in
theorem total_types (v : Index→G) (hG : Fintype.card G=16) :
    (occupied v).card+(missed v).card=15 := by
  have h := Finset.card_sdiff_add_card_eq_card
    (show occupied v⊆Finset.univ.erase 0 from by intro x hx; simp [occupied] at hx; simp [hx.1])
  change (missed v).card+(occupied v).card=(Finset.univ.erase (0:G)).card at h
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hG] at h
  omega

def allMultiplicity (v : Index→G) (a : G) : Nat :=
  (Finset.univ.filter (fun i=>v i=a)).card

theorem ordinary_size (v : Index→G) (a : G) (ha : a∈occupied v) (hG : Fintype.card G=16) :
    (ordinary v a).card+2*(missed v).card=14+(missing_hits v a).card := by
  classical
  let T := missed v
  let U := (Finset.univ.erase (0:G)).erase a
  let D := T.image (fun b=>b+a)
  have h0 : a≠0 := ((occupied_mem _ _).mp ha).1
  have hU : U.card=14 := by
    dsimp only [U]
    rw [Finset.card_erase_of_mem (by simp [h0]),Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hG]
  have hShift (x : G) : x∈D ↔ x+a∈T := by
    constructor
    · intro hx
      obtain ⟨y,hy,hz⟩ := Finset.mem_image.mp hx
      rw [←hz,add_assoc,binary_add_self,add_zero]
      exact hy
    · intro hx
      exact Finset.mem_image.mpr ⟨x+a,hx,by rw [add_assoc,binary_add_self,add_zero]⟩
  have hT (x : G) (hx : x∈T) : x≠0 ∧ x≠a := by
    have hh := (missed_mem _ _).mp hx
    exact ⟨hh.1,fun h=>((occupied_mem _ _).mp ha).2.elim (fun i hi=>hh.2 i (hi.trans h.symm))⟩
  have hTU : T⊆U := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hT x hx
    simp [U,h₁,h₂]
  have hDU : D⊆U := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hT (x+a) ((hShift x).mp hx)
    have h₀ : x≠0 := fun h=>h₂ (by rw [h,zero_add])
    have h₃ : x≠a := fun h=>h₁ (by rw [h,binary_add_self])
    simp [U,h₀,h₃]
  have hOT (x : G) (hx : x≠0) : x∈occupied v ↔ x∉T := by
    change x∈occupied v ↔ x∉(Finset.univ.erase 0)\occupied v
    simp [hx]
  have hO : ordinary v a=U\(T∪D) := by
    ext x
    constructor
    · intro hx
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hx
      have h₀ := ((occupied_mem _ _).mp h₁).1
      have h₃ : x≠a := fun h=>((occupied_mem _ _).mp h₂).1 (by rw [h,binary_add_self])
      have h₄ := ((occupied_mem _ _).mp h₂).1
      exact Finset.mem_sdiff.mpr ⟨by simp [U,h₀,h₃],fun h=>
        (Finset.mem_union.mp h).elim ((hOT x h₀).mp h₁)
          (fun hh=>(hOT (x+a) h₄).mp h₂ ((hShift x).mp hh))⟩
    · intro hx
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hx
      have h₀ : x≠0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      have h₃ : x≠a := (Finset.mem_erase.mp hu).1
      have h₄ : x+a≠0 := fun h=>h₃ (by
        have H := congrArg (·+a) h
        change x+a+a=0+a at H
        rwa [add_assoc,binary_add_self,add_zero,zero_add] at H)
      exact Finset.mem_filter.mpr ⟨(hOT x h₀).mpr (fun h=>hn (Finset.mem_union_left _ h)),
        (hOT _ h₄).mpr (fun h=>hn (Finset.mem_union_right _ ((hShift x).mpr h)))⟩
  have hM : missing_hits v a=T∩D := by
    ext x
    rw [missing_hits,Finset.mem_filter,Finset.mem_inter,hShift]
  have hC := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hTU hDU)
  rw [←hO,hU] at hC
  have hD : D.card=T.card := Finset.card_image_of_injective _ (fun _ _ h=>add_right_cancel h)
  have hCd := Finset.card_union_add_card_inter T D
  rw [←hM,hD] at hCd
  change (ordinary v a).card+2*T.card=14+(missing_hits v a).card
  omega

omit [Module Bit G] in
private theorem hits_card (v : Index→G) (a : G) :
    (missing_hits v a).card=∑ b∈missed v,if b+a∈missed v then 1 else (0:Nat) := by
  unfold missing_hits
  rw [Finset.card_filter]

omit [Module Bit G] in
theorem sum_missed (v : Index→G) :
    (∑ a∈occupied v,(missing_hits v a).card)≤(missed v).card*((missed v).card-1) := by
  classical
  let T := missed v
  let O := occupied v
  have H (b : G) (hb : b∈T) : (∑ a∈O,if b+a∈T then 1 else (0:Nat))≤T.card-1 := by
    rw [←Finset.card_filter,←Finset.card_erase_of_mem hb]
    apply Finset.card_le_card_of_injOn (b+·) _ (fun _ _ _ _ h=>add_left_cancel h)
    intro a ha
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp ha
    have h0 := ((occupied_mem _ _).mp h).1
    exact Finset.mem_erase.mpr ⟨fun hh=>h0 (add_left_cancel (hh.trans (add_zero _).symm)),h'⟩
  have he := Finset.sum_le_sum H
  rw [Finset.sum_const,nsmul_eq_mul] at he
  change (∑ a∈O,(missing_hits v a).card)≤T.card*(T.card-1)
  simp only [hits_card]
  rw [Finset.sum_comm]
  simpa only [Nat.cast_id] using he

omit [Module Bit G] in
theorem sum_extras (v : Index→G) (hG : Fintype.card G=16) :
    (∑ a∈occupied v,extraBit v a)≤(missed v).card := by
  classical
  let O := occupied v
  let c := Finset.univ.image v
  have ha (x : G) (hx : x∈O) : 1+extraBit v x≤allMultiplicity v x := by
    obtain ⟨_,i,hi⟩ := (occupied_mem _ _).mp hx
    by_cases hh : extra v x
    · have he := hh
      obtain ⟨_,j,k,hjk,hj,hk⟩ := hh
      have hS : ({j,k}:Finset Index)⊆Finset.univ.filter (fun i=>v i=x) := by
        intro i hi
        rw [Finset.mem_insert,Finset.mem_singleton] at hi
        rcases hi with rfl|rfl <;> simp [hj,hk]
      have H := Finset.card_le_card hS
      rw [Finset.card_pair hjk] at H
      simpa [extraBit,he,allMultiplicity] using H
    · have hp : 0<allMultiplicity v x :=
        Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      simp [extraBit,hh]
      omega
  have hSum := Finset.sum_le_sum ha
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at hSum
  have hc : O⊆c := Finset.erase_subset _ _
  have hC := Finset.sum_le_sum_of_subset (f:=allMultiplicity v) hc
  have hN := Finset.card_eq_sum_card_image v (Finset.univ:Finset Index)
  rw [Finset.card_univ,show Fintype.card Index=15 by decide] at hN
  change 15=∑ a∈c,allMultiplicity v a at hN
  rw [←hN] at hC
  have H := total_types v hG
  change O.card+(missed v).card=15 at H
  change (∑ a∈O,extraBit v a)≤(missed v).card
  simp only [Nat.cast_id] at hSum
  omega

#print axioms ordinary_size
#print axioms sum_missed
#print axioms sum_extras
end Zaremsky.FlatTypeIncidence
