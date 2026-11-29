import ZaremskyBarycentricMesh
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Zaremsky.Simplicial.FiniteSupport

noncomputable section
open scoped BigOperators unitInterval
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T
local instance (priority := low) (T : Type) [Finite T] : Fintype T := Fintype.ofFinite T

def stepTime (N i : Nat) : I :=
  ⟨min 1 ((i:ℝ)/N), le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem stepTime_zero (N : Nat) : stepTime N 0 = 0 := by
  apply Subtype.ext
  simp [stepTime]

theorem stepTime_last (N : Nat) (hN : 0 < N) : stepTime N N = 1 := by
  apply Subtype.ext
  have h : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [stepTime,h]

theorem stepTime_dist (N i : Nat) (hi : i < N) :
    dist (stepTime N i) (stepTime N (i+1)) = (1:ℝ)/N := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have h₁ : (i:ℝ) ≤ N := by exact_mod_cast hi.le
  have h₂ : ((i+1:Nat):ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hi
  change dist (min 1 ((i:ℝ)/N)) (min 1 (((i+1:Nat):ℝ)/N)) = _
  rw [min_eq_right ((div_le_one hn).mpr h₁),min_eq_right ((div_le_one hn).mpr h₂),
    dist_comm,Real.dist_eq,← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,
    abs_of_nonneg (by positivity)]

def highThreshold (S : FiniteComplex) : ℝ := 1 / (vertexCount S + 1 : ℝ)

theorem highThreshold_pos (S : FiniteComplex) : 0 < highThreshold S := by
  unfold highThreshold
  positivity

theorem high_coordinate (S : FiniteComplex) (x : Realization S.K) :
    ∃ v : S.V, highThreshold S ≤ x.val v := by
  by_contra! h
  have hm : ∑ v : S.V, x.val v ≤ ∑ _ : S.V, highThreshold S :=
    Finset.sum_le_sum (fun v _ => (h v).le)
  rw [(coordinates S.K x).2,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hm
  change 1 ≤ (vertexCount S : ℝ) * highThreshold S at hm
  have he : (vertexCount S : ℝ) * highThreshold S = meshFactor S := by
    unfold highThreshold meshFactor
    ring
  rw [he] at hm
  exact not_le_of_gt (meshFactor_lt_one S) hm

def totalPosition (S : FiniteComplex) (r : Nat) (p : Realization S.K)
    (u : (S.iter r).V) : Realization S.K := by
  classical
  exact if h : (S.iter r).K.face {u} then positionPoint S r u h else p

theorem totalPosition_coe (S : FiniteComplex) (r : Nat) (p : Realization S.K)
    (u : (S.iter r).V) (hu : (S.iter r).K.face {u}) :
    (totalPosition S r p u).val = position S r u := by
  simp [totalPosition,hu,positionPoint]

theorem totalPosition_dist (S : FiniteComplex) (r : Nat) (p : Realization S.K)
    (s : Finset (S.iter r).V) (hs : (S.iter r).K.face s)
    (u : (S.iter r).V) (hu : u ∈ s) (v : (S.iter r).V) (hv : v ∈ s) :
    dist (totalPosition S r p u) (totalPosition S r p v) ≤ meshFactor S ^ r := by
  change dist (totalPosition S r p u).val (totalPosition S r p v).val ≤ _
  rw [totalPosition_coe _ _ _ _ ((S.iter r).K.down hs (Finset.singleton_subset_iff.mpr hu)),
    totalPosition_coe _ _ _ _ ((S.iter r).K.down hs (Finset.singleton_subset_iff.mpr hv))]
  apply (dist_pi_le_iff (pow_nonneg (meshFactor_nonneg S) _)).mpr
  intro j
  rw [Real.dist_eq]
  exact position_mesh S r s hs u hu v hv j

theorem coordinate_dist_le (S : FiniteComplex) (x y : Realization S.K) (v : S.V) :
    |x.val v - y.val v| ≤ dist x y := by
  change |x.val v - y.val v| ≤ dist x.val y.val
  rw [← Real.dist_eq]
  exact (dist_pi_le_iff dist_nonneg).mp le_rfl v

/-- A continuous contraction of the finite coordinate realization forces augmented acyclicity.
Only uniform continuity and explicit barycenters are used, not a homology comparison theorem. -/
theorem acyclic_of_contractible_realization (S : FiniteComplex)
    (h : ContractibleSpace (Realization S.K)) : Acyclic S.K := by
  classical
  obtain ⟨p,⟨F⟩⟩ := (contractible_iff_id_nullhomotopic _).mp h
  have hp := highThreshold_pos S
  obtain ⟨δ,hδ,uniform⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous F.continuous)
    (highThreshold S) hp
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one hδ (meshFactor_lt_one S)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (1/δ))
  have hNP : (0:ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNS : (1:ℝ)/N < δ := by
    have hh := (le_max_right (0:ℝ) (1/δ)).trans_lt hN
    apply (div_lt_iff₀ hNP).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hh
  let P (u : (S.iter r).V) := totalPosition S r p u
  let label (i : Nat) (u : (S.iter r).V) := (high_coordinate S (F (stepTime N i,P u))).choose
  have hlabel i u : highThreshold S ≤ (F (stepTime N i,P u)).val (label i u) :=
    (high_coordinate S (F (stepTime N i,P u))).choose_spec
  have tests (s : Finset (S.iter r).V) (hs : (S.iter r).K.face s) (u : (S.iter r).V)
      (hu : u ∈ s) (v : (S.iter r).V) (hv : v ∈ s) (i j : Nat)
      (ht : dist (stepTime N i) (stepTime N j) < δ) :
      0 < (F (stepTime N i,P u)).val (label j v) := by
    have hIn : dist (stepTime N i,P u) (stepTime N j,P v) < δ := by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨ht,(totalPosition_dist S r p s hs u hu v hv).trans_lt hr⟩
    have hOut := uniform hIn
    have hCoord := (coordinate_dist_le S _ _ (label j v)).trans_lt hOut
    have hdiff := (abs_lt.mp hCoord).1
    linarith [hlabel j v]
  let L (i : Nat) : Map (S.iter r).K S.K :=
    ⟨label i, by
      intro s _ hs
      by_cases hn : s.Nonempty
      · obtain ⟨u,hu⟩ := hn
        apply S.K.down (realSupport_face S.K (F (stepTime N i,P u)))
        intro w hw
        obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tests s hs u hu v hv i i (by simpa)⟩
      · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using S.K.empty⟩
  have hstep (i : Nat) (hi : i < N) : Contiguous (L i) (L (i+1)) := by
    intro s hs
    by_cases hn : s.Nonempty
    · obtain ⟨u,hu⟩ := hn
      apply S.K.down (realSupport_face S.K (F (stepTime N i,P u)))
      intro w hw
      obtain h | h := Finset.mem_union.mp hw <;> obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tests s hs u hu v hv i i (by simpa)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,tests s hs u hu v hv i (i+1) (stepTime_dist N i hi ▸ hNS)⟩
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hn] using S.K.empty
  have hstart : Contiguous (iterCollapse S r) (L 0) := by
    intro s hs
    apply S.K.down (baseUnion_face S r s hs)
    intro w hw
    obtain h | h := Finset.mem_union.mp hw <;> obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
    · exact positive_of_mem_simplex (position_mem S r s hs u hu) (iterCollapse_positive S r u
        ((S.iter r).K.down hs (Finset.singleton_subset_iff.mpr hu)))
    · have hh := hlabel 0 u
      rw [stepTime_zero,F.apply_zero] at hh
      change highThreshold S ≤ (P u).val (label 0 u) at hh
      change highThreshold S ≤ (totalPosition S r p u).val (label 0 u) at hh
      rw [totalPosition_coe _ _ _ _ ((S.iter r).K.down hs (Finset.singleton_subset_iff.mpr hu))] at hh
      exact positive_of_mem_simplex (position_mem S r s hs u hu) (hp.trans_le hh)
  obtain ⟨v,hv⟩ := realSupport_nonempty S.K p
  have hvs : v ∈ Finset.univ.filter (fun a => 0 < p.val a) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
  have hvf : S.K.face {v} := S.K.down (realSupport_face S.K p) (Finset.singleton_subset_iff.mpr hvs)
  have hlast : Contiguous (L N) (constantMap v hvf) := by
    intro s hs
    apply S.K.down (realSupport_face S.K p)
    intro w hw
    obtain hh | hh := Finset.mem_union.mp hw <;> obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hh
    · have hl := hlabel N u
      rw [stepTime_last N (Nat.cast_pos.mp hNP),F.apply_one] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp.trans_le hl⟩
    · exact hvs
  have hpath (i : Nat) (hi : i ≤ N) : Relation.ReflTransGen Contiguous (L 0) (L i) := by
    induction i with
    | zero => exact Relation.ReflTransGen.refl
    | succ i ih => exact (ih (Nat.le_of_succ_le hi)).tail (hstep i (Nat.lt_of_succ_le hi))
  apply acyclic_of_iterated_contiguity S r v hvf
  exact ((Relation.ReflTransGen.single hstart).trans (hpath N le_rfl)).tail hlast

#print axioms acyclic_of_contractible_realization
end
end Zaremsky.Simplicial.FiniteSupport
