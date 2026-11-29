import ZaremskyCubicRestriction

namespace Zaremsky.CubicUniqueness
open Zaremsky.AffineBaseline Zaremsky.CubicContractions

variable {W : Type*} [AddCommGroup W]

def pairForm (F G : W →+ Trip) (x y z : W) : Bit :=
  CubicContractions.dot (cross (F x) (F y)) (F z) + CubicContractions.dot (cross (G x) (G y)) (G z)

theorem kernels_union (F G F' G' : W →+ Trip)
    (h : Function.Surjective (F.prod G)) (h' : Function.Surjective (F'.prod G'))
    (he : pairForm F G = pairForm F' G') :
    ∀ x, (x∈F.ker ∨ x∈G.ker) ↔ (x∈F'.ker ∨ x∈G'.ker) := by
  intro x
  obtain ⟨R,hR,hi⟩ := contraction_index F G h x
  obtain ⟨S,hS,hj⟩ := contraction_index F' G' h' x
  have hrs : R=S := by
    ext y
    rw [hR,hS]
    change (∀ z, pairForm F G x y z=0) ↔ (∀ z, pairForm F' G' x y z=0)
    rw [he]
  have hrange (F G : W →+ Trip) (R : AddSubgroup W)
      (h : R.index = if F x=0 ∧ G x=0 then 1 else if F x=0 ∨ G x=0 then 4 else 16) :
      (x∈F.ker ∨ x∈G.ker) ↔ R.index≤4 := by
    classical
    change (F x=0 ∨ G x=0) ↔ R.index≤4
    rw [h]
    by_cases hf : F x=0 <;> by_cases hg : G x=0 <;> simp [hf,hg]
  rw [hrange F G R hi,hrange F' G' S hj,hrs]

private theorem sub_union (H A B : AddSubgroup W)
    (h : ∀ x∈H, x∈A ∨ x∈B) : H ≤ A ∨ H ≤ B := by
  classical
  by_cases ha : H ≤ A
  · exact Or.inl ha
  · right
    obtain ⟨u,hu,hua⟩ : ∃ u ∈ H, u∉A := by
      by_contra! he
      exact ha he
    have hub := (h u hu).resolve_left hua
    intro v hv
    by_contra hvb
    have hva := (h v hv).resolve_right hvb
    rcases h (u+v) (H.add_mem hu hv) with haz | hbz
    · apply hua
      have hx := A.sub_mem haz hva
      simpa only [add_sub_cancel_right] using hx
    · apply hvb
      have hx := B.sub_mem hbz hub
      simpa only [add_comm u v,add_sub_cancel_right] using hx

private theorem match_two (A B C D : AddSubgroup W)
    (hAB : ¬ A≤B) (hBA : ¬ B≤A) (hCD : ¬ C≤D) (hDC : ¬ D≤C)
    (he : ∀ x, (x∈A ∨ x∈B) ↔ (x∈C ∨ x∈D)) :
    (A=C ∧ B=D) ∨ (A=D ∧ B=C) := by
  have hA := sub_union A C D (fun x h => (he x).mp (Or.inl h))
  have hB := sub_union B C D (fun x h => (he x).mp (Or.inr h))
  have hC := sub_union C A B (fun x h => (he x).mpr (Or.inl h))
  have hD := sub_union D A B (fun x h => (he x).mpr (Or.inr h))
  rcases hA with ha|ha <;> rcases hB with hb|hb
  · exact (hC.elim (fun hc => hBA (hb.trans hc)) (fun hc => hAB (ha.trans hc))).elim
  · have hc := hC.resolve_right (fun hc => hCD (hc.trans hb))
    have hd := hD.resolve_left (fun hd => hDC (hd.trans ha))
    exact Or.inl ⟨le_antisymm ha hc,le_antisymm hb hd⟩
  · have hc := hC.resolve_left (fun hc => hCD (hc.trans ha))
    have hd := hD.resolve_right (fun hd => hDC (hd.trans hb))
    exact Or.inr ⟨le_antisymm ha hd,le_antisymm hb hc⟩
  · exact (hD.elim (fun hd => hBA (hb.trans hd)) (fun hd => hAB (ha.trans hd))).elim

private theorem incomparable (F G : W →+ Trip) (hs : Function.Surjective (F.prod G)) :
    ¬ (F.ker ≤ G.ker) ∧ ¬ (G.ker ≤ F.ker) := by
  have hn : ((1,0,0):Trip) ≠ 0 := by decide
  constructor
  · intro h
    obtain ⟨v,hv⟩ := hs (0,(1,0,0))
    have hf : F v=0 := congrArg Prod.fst hv
    have hg : G v=(1,0,0) := congrArg Prod.snd hv
    have hzero : G v=0 := h hf
    exact hn (hg.symm.trans hzero)
  · intro h
    obtain ⟨v,hv⟩ := hs ((1,0,0),0)
    have hf : F v=(1,0,0) := congrArg Prod.fst hv
    have hg : G v=0 := congrArg Prod.snd hv
    have hzero : F v=0 := h hg
    exact hn (hf.symm.trans hzero)

/-- The two factor kernels are intrinsically recoverable, up to
interchange, from the leading form of the disjoint cubic products. -/
theorem recover_pair (F G F' G' : W →+ Trip)
    (h : Function.Surjective (F.prod G)) (h' : Function.Surjective (F'.prod G'))
    (he : pairForm F G = pairForm F' G') :
    (F.ker=F'.ker ∧ G.ker=G'.ker) ∨ (F.ker=G'.ker ∧ G.ker=F'.ker) := by
  obtain ⟨hA,hB⟩ := incomparable F G h
  obtain ⟨hC,hD⟩ := incomparable F' G' h'
  exact match_two _ _ _ _ hA hB hC hD (kernels_union F G F' G' h h' he)

#print axioms recover_pair
end Zaremsky.CubicUniqueness
