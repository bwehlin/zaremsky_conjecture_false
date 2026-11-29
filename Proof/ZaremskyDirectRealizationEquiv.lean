import ZaremskyDirectRealization
import ZaremskyWeakRealization

open scoped BigOperators
open Zaremsky.Simplicial.FiniteSupport
open Set

namespace Zaremsky.DirectRealization
noncomputable section

variable {V : Type} {K : SimplicialComplex V}

private theorem one_bound {s : Finset V} (p : Chart s) (v : V) : p.val v ≤ 1 := by
  classical
  by_cases h : v ∈ s
  · rw [←p.property.2.1]
    exact Finset.single_le_sum (fun i _ => p.property.1 i) h
  · simp [p.property.2.2 v h]

private def toWeak (q : Space K) : WeakRealization K := by
  refine ⟨q.val.val, ?_⟩
  obtain ⟨s, hs, hpos, hsum⟩ := q.property
  exact ⟨⟨s,hs⟩, fun v => (q.val.bounded v).1, hsum,
    fun v hv => le_antisymm (le_of_not_gt (fun h => hv ((hpos v).2 h))) (q.val.bounded v).1⟩

private def fromWeak (p : WeakRealization K) : Space K := by
  classical
  let s := p.exists_chart.choose
  let q : Chart s.val := ⟨p.val, p.exists_chart.choose_spec⟩
  refine ⟨⟨p.val, fun v => ⟨q.property.1 v, one_bound q v⟩, s.val, q.property.2.2⟩, ?_⟩
  let a := s.val.filter (fun v => 0 < p.val v)
  refine ⟨a, K.down s.property (Finset.filter_subset _ _), ?_, ?_⟩
  · intro v
    simp only [a, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun h => by
      by_contra hn
      change 0 < q.val v at h
      rw [q.property.2.2 v hn] at h
      exact lt_irrefl 0 h
  · have sub : a ⊆ s.val := Finset.filter_subset _ _
    exact (Finset.sum_subset sub (fun v hv ha =>
      le_antisymm (le_of_not_gt (fun h => ha (Finset.mem_filter.mpr ⟨hv,h⟩))) (q.property.1 v))).trans
        q.property.2.1

private theorem from_val (p : WeakRealization K) : (fromWeak p).val.val = p.val := rfl

private theorem finiteCube_ext {x y : FiniteCube V} (h : x.val=y.val) : x=y := by
  cases x; cases y; congr

private theorem left_inv : Function.LeftInverse (fromWeak (K:=K)) toWeak := by
  intro p
  apply Subtype.ext
  exact finiteCube_ext rfl

private theorem right_inv : Function.RightInverse (fromWeak (K:=K)) toWeak := by
  intro p
  exact WeakRealization.ext rfl

private theorem continuous_fromWeak : Continuous (fromWeak (K:=K)) := by
  rw [weak_continuous_iff]
  intro s
  let f (p : Chart s.val) : Cube s.val := ⟨p.val, fun v => ⟨p.property.1 v, one_bound p v⟩, p.property.2.2⟩
  have hf : Continuous f := Continuous.subtype_mk continuous_subtype_val _
  have hc : Continuous (cubeInclusion s.val) := continuous_iSup_rng (i:=s.val) continuous_coinduced_rng
  apply continuous_induced_rng.mpr
  convert hc.comp hf using 1
  rfl

private theorem chart_closed (s : Finset V) : IsClosed (chartSet s) := by
  classical
  have eq : chartSet s =
      {p : V → ℝ | ∀ v, 0 ≤ p v} ∩
      ({p : V → ℝ | (∑ v ∈ s, p v) = 1} ∩ {p : V → ℝ | ∀ v : {v // v ∉ s}, p v.val = 0}) := by
    ext p
    simp only [chartSet, mem_ofPred_eq, mem_inter_iff, Subtype.forall]
  rw [eq]
  have ev (v : V) : Continuous (fun p : V → ℝ => p v) := continuous_apply v
  have hn : IsClosed {p : V → ℝ | ∀ v, 0 ≤ p v} := by
    rw [show {p : V → ℝ | ∀ v, 0 ≤ p v} = ⋂ v : V, {p : V → ℝ | 0 ≤ p v} by ext p; simp]
    exact isClosed_iInter fun v => isClosed_le continuous_const (ev v)
  have hz : IsClosed {p : V → ℝ | ∀ v : {v // v ∉ s}, p v.val = 0} := by
    rw [show {p : V → ℝ | ∀ v : {v // v ∉ s}, p v.val = 0} =
         ⋂ v : {v : V // v ∉ s}, {p : V → ℝ | p v.val = 0} by ext p; simp]
    exact isClosed_iInter fun v => isClosed_eq (ev v.val) continuous_const
  exact hn.inter ((isClosed_eq (continuous_finsetSum s fun v _ => ev v) continuous_const).inter hz)

private theorem chart_image_closed (s : {s : Finset V // K.face s})
    {D : Set (WeakRealization K)} (hD : IsClosed D) :
    IsClosed (Subtype.val '' (chartMap s ⁻¹' D)) :=
  (chart_closed s.val).isClosedEmbedding_subtypeVal.isClosedMap _
    (hD.preimage (continuous_chartMap s))

-- A closed set in the face topology has closed image in every finite cube.
private theorem ambient_image_closed {D : Set (WeakRealization K)} (hD : IsClosed D) :
    IsClosed ((fun p : WeakRealization K => (fromWeak p).val) '' D) := by
  classical
  rw [isClosed_iSup_iff]
  intro A
  rw [isClosed_coinduced]
  let good := A.powerset.filter K.face
  let closedOn (s : ↥good) : Set (Cube A) :=
    Subtype.val ⁻¹' (Subtype.val '' (chartMap ⟨s.val, (Finset.mem_filter.mp s.property).2⟩ ⁻¹' D))
  have he : cubeInclusion A ⁻¹' ((fun p : WeakRealization K => (fromWeak p).val) '' D) =
      ⋃ s : ↥good, closedOn s := by
    ext q
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, closedOn]
    constructor
    · rintro ⟨p, hp, hq⟩
      have hv : p.val = q.val := congrArg FiniteCube.val hq
      let a := (fromWeak p).property.choose
      have ha := (fromWeak p).property.choose_spec
      have hsubset : a ⊆ A := by
        intro v h
        by_contra hn
        have H := (ha.2.1 v).1 h
        change 0 < p.val v at H
        rw [hv,q.property.2 v hn] at H
        exact lt_irrefl 0 H
      have hgood : a ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubset,ha.1⟩
      have hchart : p.val ∈ chartSet a :=
        ⟨fun v => (fromWeak p).val.bounded v |>.1, ha.2.2,
          fun v hn => le_antisymm (le_of_not_gt fun h => hn ((ha.2.1 v).2 h))
            ((fromWeak p).val.bounded v).1⟩
      exact ⟨⟨a,hgood⟩,⟨p.val,hchart⟩,hp,hv⟩
    · rintro ⟨s,p,hp,hq⟩
      refine ⟨chartMap ⟨s.val,(Finset.mem_filter.mp s.property).2⟩ p,hp,?_⟩
      exact finiteCube_ext hq
  rw [he]
  exact isClosed_iUnion_of_finite fun s => (chart_image_closed _ hD).preimage continuous_subtype_val

private theorem continuous_toWeak : Continuous (toWeak (K:=K)) := by
  rw [continuous_iff_isClosed]
  intro D hD
  have he : toWeak ⁻¹' D = Subtype.val ⁻¹' ((fun p : WeakRealization K => (fromWeak p).val) '' D) := by
    ext q
    constructor
    · intro h
      exact ⟨toWeak q,h,congrArg Subtype.val (left_inv q)⟩
    · rintro ⟨p,hp,hq⟩
      have hh : fromWeak p = q := Subtype.ext hq
      change toWeak q ∈ D
      rw [←hh, right_inv p]
      exact hp
  rw [he]
  exact (ambient_image_closed hD).preimage continuous_subtype_val

/-- The direct-limit/subspace model and the face-simplex model have the same topology. -/
def homeomorph (K : SimplicialComplex V) : Space K ≃ₜ WeakRealization K where
  toFun := toWeak
  invFun := fromWeak
  left_inv := left_inv
  right_inv := right_inv
  continuous_toFun := continuous_toWeak
  continuous_invFun := continuous_fromWeak


/-- The comparison preserves every vertex weight. -/
theorem homeomorph_val (K : SimplicialComplex V) (t : Space K) :
    (homeomorph K t).val = t.val.val := rfl

/-- A zero-filled finite cube is literally the product of one unit interval
per vertex in `A`, with the product topology. -/
def cubeCoordinates (A : Finset V) : Cube A ≃ₜ (↥A → Set.Icc (0 : ℝ) 1) := by
  classical
  let extend (x : ↥A → Set.Icc (0 : ℝ) 1) (v : V) : ℝ :=
    if h : v ∈ A then (x ⟨v,h⟩).val else 0
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  refine
    { toFun := fun t v => ⟨t.val v.val,t.property.1 v.val⟩
      invFun := fun x => ⟨extend x, ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · refine ⟨?_, ?_⟩
    · intro v
      by_cases hv : v ∈ A
      · simpa only [extend,dite_eq_left hv] using (x ⟨v,hv⟩).property
      · simpa only [extend,dite_eq_right hv] using hzero
    · intro v hv
      simp [extend,hv]
  · intro t
    apply Subtype.ext
    funext v
    by_cases h : v ∈ A
    · simp [extend,h]
    · simp [extend,h,t.property.2 v h]
  · intro x
    funext v
    apply Subtype.ext
    simp [extend,v.property]
  · apply continuous_pi
    intro v
    apply Continuous.subtype_mk
    exact (continuous_apply v.val).comp continuous_subtype_val
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro v
    by_cases hv : v ∈ A
    · simp only [extend,dite_eq_left hv]
      exact continuous_subtype_val.comp (continuous_apply (⟨v,hv⟩ : ↥A))
    · simpa only [extend,dite_eq_right hv] using (continuous_const : Continuous (fun _ : ↥A → Set.Icc (0 : ℝ) 1 => (0 : ℝ)))

end
end Zaremsky.DirectRealization
