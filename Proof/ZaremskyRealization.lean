import ZaremskyIteratedContiguity
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Zaremsky.Simplicial.FiniteSupport

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T
local instance (priority := low) (T : Type) [Finite T] : Fintype T := Fintype.ofFinite T

variable {V : Type} (K : Complex V) [Finite V]

def simplex (s : Finset V) : Set (V → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∑ v, p v) = 1 ∧ ∀ v, v ∉ s → p v = 0}

def realizationSet : Set (V → ℝ) := ⋃ s : {s : Finset V // K.face s}, simplex s.val

abbrev Realization := ↥(realizationSet K)

theorem simplex_closed (s : Finset V) : IsClosed (simplex s) := by
  have he : simplex s =
      (⋂ v : V, {p | (0:ℝ) ≤ p v}) ∩
        ({p | (∑ v : V, p v) = 1} ∩ ⋂ v : V, ⋂ (_ : v ∉ s), {p | p v = 0}) := by
    ext p
    simp [simplex]
  rw [he]
  apply IsClosed.inter (isClosed_iInter (fun v => isClosed_le continuous_const (continuous_apply v)))
  exact IsClosed.inter (isClosed_eq (continuous_finsetSum _ (fun v _ => continuous_apply v)) continuous_const)
    (isClosed_iInter (fun v => isClosed_iInter (fun _ => isClosed_eq (continuous_apply v) continuous_const)))

theorem realization_closed : IsClosed (realizationSet K) := by
  apply isClosed_iUnion_of_finite
  intro s
  exact simplex_closed s.val

theorem coordinates (p : Realization K) :
    (∀ v, 0 ≤ p.val v) ∧ (∑ v, p.val v) = 1 :=
  let h := Set.mem_iUnion.mp p.property
  ⟨h.choose_spec.1,h.choose_spec.2.1⟩

theorem coordinate_le_one (p : Realization K) (v : V) : p.val v ≤ 1 := by
  rw [← (coordinates K p).2]
  exact Finset.single_le_sum (fun u _ => (coordinates K p).1 u) (Finset.mem_univ v)

theorem realSupport_face (p : Realization K) : K.face (Finset.univ.filter (fun v => 0 < p.val v)) := by
  obtain ⟨s,hs⟩ := Set.mem_iUnion.mp p.property
  apply K.down s.property
  intro v hv
  by_contra h
  have hzero := hs.2.2 v h
  exact (ne_of_gt (Finset.mem_filter.mp hv).2) hzero

instance : CompactSpace (Realization K) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsCompact (Set.pi (Set.univ : Set V) (fun _ => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hc.of_isClosed_subset (realization_closed K)
  intro x hx
  let p : Realization K := ⟨x,hx⟩
  apply Set.mem_pi.mpr
  exact fun v _ => ⟨(coordinates K p).1 v,coordinate_le_one K p v⟩

theorem realSupport_nonempty (p : Realization K) : ∃ v, 0 < p.val v := by
  by_contra! h
  have hz (v : V) : p.val v = 0 := le_antisymm (h v) ((coordinates K p).1 v)
  have he := (coordinates K p).2
  simp [hz] at he

theorem positive_of_mem_simplex {p : V → ℝ} {s : Finset V}
    (hp : p ∈ simplex s) {v : V} (h : 0 < p v) : v ∈ s :=
  Classical.byContradiction (fun hn => (ne_of_gt h) (hp.2.2 v hn))

def vertexPoint (v : V) (h : K.face {v}) : Realization K := by
  refine ⟨fun w => if w=v then 1 else 0,Set.mem_iUnion.mpr ⟨⟨{v},h⟩,?_⟩⟩
  change (∀ w : V, 0 ≤ (if w=v then 1 else 0 : ℝ)) ∧
    (∑ w : V, (if w=v then 1 else 0 : ℝ))=1 ∧
    ∀ w : V, w ∉ ({v} : Finset V) → (if w=v then 1 else 0 : ℝ)=0
  refine ⟨fun w => by split <;> norm_num,by simp,?_⟩
  intro w hw
  simp_all

theorem vertex_mem (v : V) (h : K.face {v}) {s : Finset V} (hv : v ∈ s) :
    (vertexPoint K v h).val ∈ simplex s := by
  change (∀ w : V, 0 ≤ (if w=v then 1 else 0 : ℝ)) ∧
    (∑ w : V, (if w=v then 1 else 0 : ℝ))=1 ∧ ∀ w, w ∉ s → (if w=v then 1 else 0 : ℝ)=0
  refine ⟨fun w => by split <;> norm_num,by simp,?_⟩
  intro w hw
  exact ite_eq_right (fun (he : w=v) => hw (he.symm ▸ hv))

def barycenter {I : Type} (s : Finset I) (x : I → V → ℝ) : V → ℝ :=
  fun v => (∑ u ∈ s, x u v) / s.card

theorem barycenter_mem {I : Type} (s : Finset I) (hn : s.Nonempty)
    (x : I → V → ℝ) (a : Finset V) (hx : ∀ u ∈ s, x u ∈ simplex a) :
    barycenter s x ∈ simplex a := by
  have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hn)
  refine ⟨fun v => div_nonneg (Finset.sum_nonneg (fun u hu => (hx u hu).1 v)) hp.le,?_,?_⟩
  · simp only [barycenter,div_eq_mul_inv,← Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_congr rfl (fun u hu => (hx u hu).2.1)]
    simp [hp.ne']
  · intro v hv
    simp [barycenter,Finset.sum_eq_zero (fun u hu => (hx u hu).2.2 v hv)]

theorem barycenter_positive {I : Type} (s : Finset I)
    (x : I → V → ℝ) (a : Finset V) (hx : ∀ u ∈ s, x u ∈ simplex a)
    {u : I} (hu : u ∈ s) {v : V} (h : 0 < x u v) : 0 < barycenter s x v :=
  div_pos (h.trans_le (Finset.single_le_sum (fun z hz => (hx z hz).1 v) hu))
    (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u,hu⟩))

#print axioms realization_closed
#print axioms barycenter_mem
end
end Zaremsky.Simplicial.FiniteSupport
