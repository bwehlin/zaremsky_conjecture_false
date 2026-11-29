import ZaremskyWeakRealization

namespace Zaremsky.Simplicial.FiniteSupport

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T
local instance (priority := low) (T : Type) [Finite T] : Fintype T := Fintype.ofFinite T

variable {V : Type} (K : Complex V) [Finite V]

def toWeak (p : Realization K) : WeakRealization K :=
  ⟨p.val, by
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp p.property
    exact ⟨s, (chartSet_eq_simplex s.val).symm ▸ hs⟩⟩

def fromWeak (p : WeakRealization K) : Realization K :=
  ⟨p.val, by
    obtain ⟨s,hs⟩ := p.exists_chart
    exact Set.mem_iUnion.mpr ⟨s,chartSet_eq_simplex s.val ▸ hs⟩⟩

def chartToReal (s : {s : Finset V // K.face s}) (p : Chart s.val) : Realization K :=
  ⟨p.val,Set.mem_iUnion.mpr ⟨s,chartSet_eq_simplex s.val ▸ p.property⟩⟩

theorem continuous_chartToReal (s : {s : Finset V // K.face s}) : Continuous (chartToReal K s) :=
  Continuous.subtype_mk continuous_subtype_val _

theorem continuous_fromWeak : Continuous (fromWeak K) := by
  rw [weak_continuous_iff]
  exact continuous_chartToReal K

theorem chart_compact (s : Finset V) : CompactSpace (Chart s) := by
  apply isCompact_iff_compactSpace.mp
  have hc : IsCompact (Set.pi (Set.univ : Set V) (fun _ => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  rw [chartSet_eq_simplex]
  apply hc.of_isClosed_subset (simplex_closed s)
  intro x hx
  apply Set.mem_pi.mpr
  intro v _
  refine ⟨hx.1 v,?_⟩
  rw [← hx.2.1]
  exact Finset.single_le_sum (fun u _ => hx.1 u) (Finset.mem_univ v)

theorem continuous_toWeak : Continuous (toWeak K) := by
  rw [continuous_iff_isClosed]
  intro A hA
  have he : toWeak K ⁻¹' A =
      ⋃ s : {s : Finset V // K.face s}, chartToReal K s '' (chartMap s ⁻¹' A) := by
    ext p
    constructor
    · intro hp
      obtain ⟨s,hs⟩ := Set.mem_iUnion.mp p.property
      let q : Chart s.val := ⟨p.val,(chartSet_eq_simplex s.val).symm ▸ hs⟩
      exact Set.mem_iUnion.mpr ⟨s,⟨q,hp,Subtype.ext rfl⟩⟩
    · intro hp
      obtain ⟨s,q,hq,rfl⟩ := Set.mem_iUnion.mp hp
      exact hq
  rw [he]
  apply isClosed_iUnion_of_finite
  intro s
  letI := chart_compact s.val
  exact (((hA.preimage (continuous_chartMap s)).isCompact).image
    (continuous_chartToReal K s)).isClosed

/-- For a finite complex the usual finite-dimensional coordinate and weak realizations coincide. -/
def finiteRealizationHomeomorph : Realization K ≃ₜ WeakRealization K where
  toFun := toWeak K
  invFun := fromWeak K
  left_inv _ := Subtype.ext rfl
  right_inv _ := WeakRealization.ext rfl
  continuous_toFun := continuous_toWeak K
  continuous_invFun := continuous_fromWeak K

theorem contractible_of_topological_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,Y)) (r : C(Y,X)) (h : Function.LeftInverse r i) (H : ContractibleSpace Y) :
    ContractibleSpace X := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  have H' := (((contractible_iff_id_nullhomotopic _).mp H).comp_left i).comp_right r
  have he : r.comp ((ContinuousMap.id Y).comp i) = ContinuousMap.id X :=
    ContinuousMap.ext h
  rwa [he] at H'

end
end Zaremsky.Simplicial.FiniteSupport

namespace Zaremsky.BoxSmith
open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport

/-- Conditional on Fourier rigidity, the geometric realization (with its standard
weak topology) of the original Manhattan lattice Rips complex is not contractible. -/
theorem original_manhattan_rips_noncontractible (rigid : FourierRigidity) :
    ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) := by
  intro hl
  have hb : ContractibleSpace (WeakRealization (cliqueComplex adjacent)) :=
    contractible_of_topological_retract (affine boxInclusion) (affine boxClipping)
      (affine_retract boxInclusion boxClipping clip_retract) hl
  have hc : ContractibleSpace (Realization (cliqueComplex adjacent)) :=
    (finiteRealizationHomeomorph (cliqueComplex adjacent)).contractibleSpace_iff.mpr hb
  exact original_manhattan_box_nonacyclic rigid
    (acyclic_of_contractible_realization ⟨Vertex,cliqueComplex adjacent,inferInstance⟩ hc)

#print axioms original_manhattan_rips_noncontractible
end Zaremsky.BoxSmith
