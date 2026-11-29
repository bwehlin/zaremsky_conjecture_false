import ZaremskyShortMaskBase

namespace Zaremsky.ShortMaskRanks
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.ProjectionRanks
open Zaremsky.AffineEvaluationRank Zaremsky.QuadraticWeight Zaremsky.MaskProjection
open Zaremsky.OrthogonalCharts

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

private theorem span_pairs (r : A→Bit) (a : A) [Fintype (directions r a)] (t : directions r a) :
    pairEnds r t.val=pairEnds (fun x : directions r a=>r (a+x.val)) t := by
  classical
  unfold pairEnds
  have hCover (x : A) (hx : r x*r (x+t.val)=1) : ∃ y : directions r a,a+(directions r a).subtype y=x := by
    have hb : ∀ b c : Bit,b*c=1 → b=1 := by decide
    exact span_support r a x (hb _ _ hx)
  rw [chart_weight _ a (directions r a).subtype Subtype.val_injective hCover]
  congr 1
  funext y
  change r (a+y.val)*r ((a+y.val)+t.val)=r (a+y.val)*r (a+(y.val+t.val))
  rw [add_assoc]

theorem short (r : A→Bit) (ho : Orthogonal 3 r) (hp : 0<weight r) (hs : weight r<32) :
    (weight r=16 ∧ affineRank r=5) ∨
    (weight r=24 ∧ affineRank r=7) ∨
    (weight r=28 ∧ (affineRank r=7 ∨ affineRank r=8 ∧ ∃ t≠(0:A),12≤pairEnds r t)) ∨
    (weight r=30 ∧ affineRank r=9 ∧ ∃ t≠(0:A),14≤pairEnds r t) := by
  classical
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
  have hA := (Finset.mem_filter.mp ha).2
  let W := directions r a
  letI : Fintype W := Fintype.ofFinite W
  let q : W→Bit := fun x=>r (a+x.val)
  have hh : weight r=weight q := chart_weight r a W.subtype Subtype.val_injective (span_support r a)
  have hO : Orthogonal 3 q := restrict 3 r ho a W.subtype Subtype.val_injective (span_support r a)
  have hF := ProjectionChart.span_faithful r a hA
  have hRank : affineRank r=Module.finrank Bit W+1 := evaluation_rank r a hA
  have hMove (j : Nat) (h : ∃ t≠(0:W),j≤pairEnds q t) :
      ∃ t≠(0:A),j≤pairEnds r t := by
    obtain ⟨t,ht,he⟩ := h
    exact ⟨t.val,fun h=>ht (Subtype.ext h),by rw [span_pairs r a t]; exact he⟩
  rcases ShortMaskBase.spanning_short q hO hF (hh ▸ hp) (hh ▸ hs) with h|h|h|h
  · left; exact ⟨hh.trans h.2,by rw [hRank,h.1]⟩
  · rcases h.2 with h'|h'
    · right; left; exact ⟨hh.trans h',by rw [hRank,h.1]⟩
    · right; right; left; exact ⟨hh.trans h',Or.inl (by rw [hRank,h.1])⟩
  · right; right; left
    exact ⟨hh.trans h.2.1,Or.inr ⟨by rw [hRank,h.1],hMove 12 h.2.2⟩⟩
  · right; right; right
    exact ⟨hh.trans h.2.1,by rw [hRank,h.1],hMove 14 h.2.2⟩

theorem affineRank_zero (r : A→Bit) (h : weight r=0) : affineRank r=0 := by
  classical
  have hEmpty : IsEmpty {a // r a=1} := ⟨fun x=>by
    have hp := Finset.card_pos.mpr (show (Finset.univ.filter (fun a=>r a=1)).Nonempty
      from ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩)
    change 0<weight r at hp
    omega⟩
  letI := hEmpty
  have hs : Subsingleton ({a // r a=1}→Bit) := ⟨fun _ _=>funext (fun x=>hEmpty.elim x)⟩
  letI := hs
  have hR : LinearMap.range (evaluation r)=⊥ := Subsingleton.elim _ _
  unfold affineRank
  rw [hR,finrank_bot]

omit [Module Bit A] in
theorem select_pair (r : A→Bit) (hw : 2≤weight r) : ∃ a t, t≠0 ∧ r a=1 ∧ r (a+t)=1 := by
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1<weight r by omega)
  refine ⟨a,b-a,sub_ne_zero.mpr hab.symm,(Finset.mem_filter.mp ha).2,?_⟩
  rw [add_comm,sub_add_cancel]
  exact (Finset.mem_filter.mp hb).2

theorem along_positive (r : A→Bit) (ho : Orthogonal 3 r) (t : A) (ht : t≠0)
    (hp : 0<pairEnds r t) : Nonempty (Step r t) := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hp
  have h : r a*r (a+t)=1 := (Finset.mem_filter.mp ha).2
  have H : ∀ b c : Bit,b*c=1 → b=1 ∧ c=1 := by decide
  exact along r ho t a ht (H _ _ h).1 (H _ _ h).2

#print axioms short
end Zaremsky.ShortMaskRanks
