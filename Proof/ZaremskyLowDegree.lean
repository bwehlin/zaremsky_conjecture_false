import ZaremskyHomology
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic

/-!
Low degrees of the statement's chain complex. For radius `r ≥ 1`, every cycle
on the empty simplex (reduced degree -1) and every cycle of vertices (reduced
degree 0) is a boundary, since the lattice is connected by unit steps. So a
nonbounding cycle has at least two vertices per simplex: it lies in degree ≥ 1.
-/

namespace Zaremsky.LowDegree
open scoped BigOperators
open Zaremsky

variable {d r : ℕ}

theorem boundaryCoeff_eq {n : ℕ} (y : VRChain d r (n + 1)) (b : VRSimplex d r n) :
    boundaryCoeff y b = y.sum (fun a c => if b.val ⊆ a.val then c else 0) := rfl

theorem boundaryCoeff_add {n : ℕ} (y z : VRChain d r (n + 1)) (b : VRSimplex d r n) :
    boundaryCoeff (y + z) b = boundaryCoeff y b + boundaryCoeff z b := by
  simp only [boundaryCoeff_eq]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)

theorem boundaryCoeff_single {n : ℕ} (a : VRSimplex d r (n + 1)) (c : ZMod 2)
    (b : VRSimplex d r n) :
    boundaryCoeff (Finsupp.single a c) b = if b.val ⊆ a.val then c else 0 := by
  rw [boundaryCoeff_eq]
  exact Finsupp.sum_single_index (by simp)

theorem boundaryCoeff_zero {n : ℕ} (b : VRSimplex d r n) :
    boundaryCoeff (0 : VRChain d r (n + 1)) b = 0 := rfl

theorem isBoundary_zero {n : ℕ} : IsBoundary (0 : VRChain d r n) :=
  ⟨0, fun b => (boundaryCoeff_zero b).symm⟩

theorem isBoundary_add {n : ℕ} {x x' : VRChain d r n} (h : IsBoundary x)
    (h' : IsBoundary x') : IsBoundary (x + x') := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨y', hy'⟩ := h'
  exact ⟨y + y', fun b => by rw [boundaryCoeff_add, Finsupp.add_apply, hy, hy']⟩

/-- The empty simplex. -/
def e : VRSimplex d r 0 := ⟨∅, by simp [IsVRSimplex], rfl⟩

theorem e_sub {n : ℕ} (a : VRSimplex d r n) : (e : VRSimplex d r 0).val ⊆ a.val :=
  Finset.empty_subset _

theorem eq_e (b : VRSimplex d r 0) : b = e :=
  Subtype.ext (Finset.card_eq_zero.mp b.property.2)

/-- The vertex simplex `{v}`. -/
def pt (v : Fin d → ℤ) : VRSimplex d r 1 :=
  ⟨{v}, by
    intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    subst hx hy
    simp [l1Dist], rfl⟩

theorem eq_pt (b : VRSimplex d r 1) : ∃ u, b = pt u := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp b.property.2
  exact ⟨u, Subtype.ext hu⟩

theorem pt_inj {u v : Fin d → ℤ} : (pt u : VRSimplex d r 1) = pt v ↔ u = v :=
  ⟨fun h => Finset.singleton_injective (congrArg Subtype.val h), fun h => h ▸ rfl⟩

/-- Reduced degree -1: every chain on the empty simplex bounds. -/
theorem isBoundary_zero_vertices (x : VRChain d r 0) : IsBoundary x := by
  refine ⟨Finsupp.single (pt 0) (x e), fun b => ?_⟩
  rw [boundaryCoeff_single, eq_e b]
  exact (ite_eq_left (e_sub _)).symm

/-- `v` and `w` are homologous vertices. -/
def Conn (v w : Fin d → ℤ) : Prop :=
  IsBoundary (Finsupp.single (pt v) 1 + Finsupp.single (pt w) 1 : VRChain d r 1)

theorem two_eq_zero : (1 : ZMod 2) + 1 = 0 := by decide

theorem conn_refl (v : Fin d → ℤ) : Conn (r := r) v v := by
  unfold Conn
  rw [← Finsupp.single_add, two_eq_zero, Finsupp.single_zero]
  exact isBoundary_zero

theorem conn_symm {v w : Fin d → ℤ} (h : Conn (r := r) v w) : Conn (r := r) w v := by
  unfold Conn at *
  rwa [add_comm]

theorem conn_trans {u v w : Fin d → ℤ} (h : Conn (r := r) u v) (h' : Conn (r := r) v w) :
    Conn (r := r) u w := by
  have hs := isBoundary_add h h'
  unfold Conn
  have he : (Finsupp.single (pt u) 1 + Finsupp.single (pt v) 1 +
      (Finsupp.single (pt v) 1 + Finsupp.single (pt w) 1) : VRChain d r 1) =
      Finsupp.single (pt u) 1 + Finsupp.single (pt w) 1 := by
    ext b
    simp only [Finsupp.add_apply]
    generalize (Finsupp.single (pt u) 1 : VRChain d r 1) b = p
    generalize (Finsupp.single (pt v) 1 : VRChain d r 1) b = q
    generalize (Finsupp.single (pt w) 1 : VRChain d r 1) b = t
    revert p q t
    decide
  rwa [he] at hs

theorem conn_edge {v w : Fin d → ℤ} (hvw : v ≠ w) (hd : l1Dist v w ≤ r) :
    Conn (r := r) v w := by
  have hsym : l1Dist w v = l1Dist v w := by
    unfold l1Dist; exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  have hself (z : Fin d → ℤ) : l1Dist z z ≤ r := by simp [l1Dist]
  have hface : IsVRSimplex d r {v, w} := by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact hself _
    · exact hd
    · exact hsym ▸ hd
    · exact hself _
  let a : VRSimplex d r 2 := ⟨{v, w}, hface, Finset.card_pair hvw⟩
  refine ⟨Finsupp.single a 1, fun b => ?_⟩
  obtain ⟨u, rfl⟩ := eq_pt b
  have hsub : (pt u : VRSimplex d r 1).val ⊆ a.val ↔ u = v ∨ u = w := by
    change ({u} : Finset _) ⊆ {v, w} ↔ _
    simp
  simp only [boundaryCoeff_single, Finsupp.add_apply, Finsupp.single_apply, pt_inj, hsub]
  by_cases h1 : v = u <;> by_cases h2 : w = u
  · exact absurd (h1.trans h2.symm) hvw
  all_goals simp_all [eq_comm]

theorem conn_step (hr : 1 ≤ r) (v : Fin d → ℤ) (i : Fin d) :
    Conn (r := r) v (v + Pi.single i 1) := by
  apply conn_edge
  · intro h
    have := congrFun h i
    simp at this
  · have : l1Dist v (v + Pi.single i 1) = 1 := by
      unfold l1Dist
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [this]
    exact_mod_cast hr

theorem conn_line (hr : 1 ≤ r) (v : Fin d → ℤ) (i : Fin d) (t : ℤ) :
    Conn (r := r) v (v + Pi.single i t) := by
  induction t using Int.induction_on with
  | zero => simpa using conn_refl v
  | succ t ih =>
    have h := conn_step hr (v + Pi.single i t) i
    rw [add_assoc, ← Pi.single_add] at h
    exact conn_trans ih h
  | pred t ih =>
    have h := conn_step hr (v + Pi.single i (-(t : ℤ) - 1)) i
    rw [add_assoc, ← Pi.single_add, sub_add_cancel] at h
    exact conn_trans ih (conn_symm h)

theorem conn_origin (hr : 1 ≤ r) (v : Fin d → ℤ) : Conn (r := r) 0 v := by
  classical
  have key : ∀ s : Finset (Fin d), Conn (r := r) 0 (∑ i ∈ s, Pi.single i (v i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using conn_refl 0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      exact conn_trans ih (conn_line hr _ i (v i))
  simpa [Finset.univ_sum_single] using key Finset.univ

/-- Every vertex chain plus its augmentation at the origin bounds. -/
theorem isBoundary_aug (hr : 1 ≤ r) (x : VRChain d r 1) :
    IsBoundary (x + Finsupp.single (pt 0) (boundaryCoeff x e)) := by
  induction x using Finsupp.induction with
  | zero => simpa [boundaryCoeff_zero] using isBoundary_zero
  | single_add a c f _ _ ih =>
    rw [boundaryCoeff_add, boundaryCoeff_single, ite_eq_left (e_sub _),
      Finsupp.single_add, add_add_add_comm]
    refine isBoundary_add ?_ ih
    obtain ⟨u, rfl⟩ := eq_pt a
    rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
    · simpa using (isBoundary_zero : IsBoundary (0 : VRChain d r 1))
    · exact conn_symm (conn_origin hr u)

/-- Reduced degree 0: every cycle of vertices bounds when `r ≥ 1`. -/
theorem isBoundary_one_vertex (hr : 1 ≤ r) (x : VRChain d r 1) (hx : IsCycle x) :
    IsBoundary x := by
  have h := isBoundary_aug hr x
  rwa [show boundaryCoeff x e = 0 from hx e, Finsupp.single_zero, add_zero] at h

/-- A nonbounding cycle has at least two vertices per simplex (degree ≥ 1). -/
theorem two_le_of_nonbounding (hr : 1 ≤ r) {n : ℕ} (x : VRChain d r n) (hx : IsCycle x)
    (hb : ¬ IsBoundary x) : 2 ≤ n := by
  match n, x with
  | 0, x => exact absurd (isBoundary_zero_vertices x) hb
  | 1, x => exact absurd (isBoundary_one_vertex hr x hx) hb
  | _ + 2, _ => omega

#print axioms two_le_of_nonbounding
end Zaremsky.LowDegree
