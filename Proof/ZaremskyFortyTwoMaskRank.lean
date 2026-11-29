import ZaremskySidonProjection

namespace Zaremsky.FortyTwoMaskRank
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.CubicNormalForm
open Zaremsky.MaskProjection Zaremsky.QuadraticWeight Zaremsky.ShortMaskRanks
open Zaremsky.LongMaskRanks Zaremsky.SidonProjection Zaremsky.AffineEvaluationRank

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

private theorem triple_inj (r : A→Bit)
    (h4 : ∀ D : Finset A,D⊆support r → D.card=4 → (∑ x∈D,x)=0 → False)
    (h6 : ∀ D : Finset A,D⊆support r → D.card=6 → (∑ x∈D,x)=0 → False) :
    Set.InjOn (fun D : Finset A=>∑ x∈D,x) ↑((support r).powersetCard 3) := by
  classical
  intro P hP Q hQ he
  change P∈(support r).powersetCard 3 at hP
  change Q∈(support r).powersetCard 3 at hQ
  obtain ⟨hPa,hPc⟩ := Finset.mem_powersetCard.mp hP
  obtain ⟨hQa,hQc⟩ := Finset.mem_powersetCard.mp hQ
  let D := (P\Q)∪(Q\P)
  let H := P∩Q
  have hD : Disjoint (P\Q) (Q\P) := Finset.disjoint_left.mpr (fun x h₁ h₂=>
    (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1)
  have hsub : D⊆support r := Finset.union_subset (Finset.sdiff_subset.trans hPa) (Finset.sdiff_subset.trans hQa)
  have hc : D.card+2*H.card=6 := by
    have h₁ := Finset.card_sdiff_add_card_inter P Q
    have h₂ := Finset.card_sdiff_add_card_inter Q P
    rw [hPc] at h₁
    rw [Finset.inter_comm Q P,hQc] at h₂
    change (P\Q).card+H.card=3 at h₁
    change (Q\P).card+H.card=3 at h₂
    dsimp [D]
    rw [Finset.card_union_of_disjoint hD]
    omega
  have heq₁ : (P\Q)∪H=P := by
    ext x
    simp only [H,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have heq₂ : (Q\P)∪H=Q := by
    ext x
    simp only [H,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hDis₁ : Disjoint (P\Q) H := Finset.disjoint_left.mpr (fun x hx hy=>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2)
  have hDis₂ : Disjoint (Q\P) H := Finset.disjoint_left.mpr (fun x hx hy=>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).1)
  have hZ : (∑ x∈D,x)=0 := by
    change (∑ x∈P,x)=(∑ x∈Q,x) at he
    have hPsum : (∑ x∈P\Q,x)+(∑ x∈H,x)=∑ x∈P,x := by
      rw [←Finset.sum_union hDis₁,heq₁]
    have hQsum : (∑ x∈Q\P,x)+(∑ x∈H,x)=∑ x∈Q,x := by
      rw [←Finset.sum_union hDis₂,heq₂]
    have h := add_right_cancel ((hPsum.trans he).trans hQsum.symm)
    dsimp [D]
    rw [Finset.sum_union hD,h,binary_add_self]
  have hsz : D.card=0 ∨ D.card=2 ∨ D.card=4 ∨ D.card=6 := by omega
  rcases hsz with h|h|h|h
  · have hEmpty := Finset.card_eq_zero.mp h
    apply Finset.Subset.antisymm
    · intro x hx
      by_cases hn : x∈Q
      · exact hn
      exfalso
      have hD' : x∈D := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
      rw [hEmpty] at hD'
      exact Finset.notMem_empty _ hD'
    · intro x hx
      by_cases hn : x∈P
      · exact hn
      exfalso
      have hD' : x∈D := Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
      rw [hEmpty] at hD'
      exact Finset.notMem_empty _ hD'
  · obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp h
    rw [he,Finset.sum_insert (by simpa using hxy),Finset.sum_singleton] at hZ
    exact (hxy (sub_eq_zero.mp ((binary_sub x y).trans hZ))).elim
  · exact (h4 D hsub h hZ).elim
  · exact (h6 D hsub h hZ).elim

/-- The equality case at weight 42 would have eleven thousand
distinct triple sums in a space of only 4096 points. -/
theorem rank42 (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=42) : affineRank r≤12 := by
  classical
  by_cases hk : affineRank r≤12
  · exact hk
  exfalso
  have hk' : affineRank r=13 := by have h := rank42_weak r ho hw; omega
  obtain ⟨hSid,hProf⟩ := rank42_projections r ho hw (by omega)
  have hNo₄ := no_four r hSid
  have hNo₆ := no_six r ho hSid (fun t s=>(hProf t s).2)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight r by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  let W := directions r a
  letI : Fintype W := Fintype.ofFinite W
  have hDim : Module.finrank Bit W=12 := by
    have H := evaluation_rank r a ha'
    change affineRank r=Module.finrank Bit W+1 at H
    omega
  let K := (support r).powersetCard 3
  have hK : K.card=11480 := by
    dsimp [K]
    rw [Finset.card_powersetCard]
    change (weight r).choose 3=11480
    rw [hw]
    decide
  have hMem (D : Finset A) (hD : D∈K) : (∑ x∈D,x)-a∈W := by
    obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hD
    have h (x : A) (hx : x∈D) : x-a∈W := Submodule.subset_span ⟨x,(support_mem _ _).mp (hs hx),rfl⟩
    have H := W.sum_mem h
    rw [Finset.sum_sub_distrib,Finset.sum_const,hc,←Nat.cast_smul_eq_nsmul Bit] at H
    rw [show ((3:Nat):Bit)=1 by decide,one_smul] at H
    exact H
  let f : {D // D∈K} → W := fun D=>⟨(∑ x∈D.val,x)-a,hMem _ D.property⟩
  have hI : Function.Injective f := by
    intro D E h
    apply Subtype.ext
    apply triple_inj r hNo₄ hNo₆ D.property E.property
    have hD : (∑ x∈D.val,x)-a=(∑ x∈E.val,x)-a := congrArg Subtype.val h
    have H := congrArg (·+a) hD
    simpa only [sub_add_cancel] using H
  have H := Fintype.card_le_of_injective f hI
  rw [Fintype.card_coe,hK,Module.card_eq_pow_finrank (K:=Bit) (V:=W),hDim,ZMod.card] at H
  norm_num at H

#print axioms rank42
end Zaremsky.FortyTwoMaskRank
