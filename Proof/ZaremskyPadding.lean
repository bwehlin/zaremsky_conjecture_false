import ZaremskyConjectureFalse

/-!
Binary padding. Let `B` be the original Manhattan box of radius `r₀ = 18462`
in `15943` coordinates and `B_k = B × {0,1}^k`. The flips of the last `k`
coordinates commute with the box involutions, and the orbit over a box point
has diameter `k`. So the Smith argument for `B` at radius `r₀` runs verbatim
for `B_k` at radius `r₀ + k`. Embedding `B_k` in `ℤⁿ` with the remaining
coordinates zero is a simplicial retract at that radius whenever
`15943 + k ≤ n`. This covers every `18462 ≤ r ≤ n + 2519`, in particular
`r = n` for every `n ≥ 18462`. No homological degree is identified.
-/

namespace Zaremsky.Padding
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport Zaremsky.BoxSmith

variable (k : ℕ)

abbrev PVertex := Vertex × (Fin k → Bool)
abbrev PMove := Move × (Fin k → Bool)

/-- Hamming distance on the padding bits. -/
def ham {k : ℕ} (a b : Fin k → Bool) : Int := ∑ t, bitDist (a t) (b t)

/-- Manhattan distance of the padded box, compared with radius `18462 + k`. -/
def padAdj (p q : PVertex k) : Prop :=
  manhattan (latticePoint p.1) (latticePoint q.1) + ham p.2 q.2 ≤ 18462 + k

def pmove {k : ℕ} (g : PMove k) (p : PVertex k) : PVertex k :=
  (move g.1 p.1, fun t => xor (g.2 t) (p.2 t))

private theorem bitDist_xor (g a b : Bool) : bitDist (xor g a) (xor g b) = bitDist a b := by
  cases g <;> cases a <;> cases b <;> decide

private theorem bitDist_le (a b : Bool) : bitDist a b ≤ 1 := by
  cases a <;> cases b <;> decide

private theorem bitDist_not (a : Bool) : bitDist a (!a) = 1 := by
  cases a <;> decide

theorem ham_xor {k : ℕ} (g a b : Fin k → Bool) :
    ham (fun t => xor (g t) (a t)) (fun t => xor (g t) (b t)) = ham a b := by
  simp only [ham, bitDist_xor]

theorem ham_le {k : ℕ} (a b : Fin k → Bool) : ham a b ≤ k := by
  unfold ham
  calc (∑ t, bitDist (a t) (b t)) ≤ ∑ _t : Fin k, (1 : Int) :=
        Finset.sum_le_sum (fun t _ => bitDist_le _ _)
    _ = k := by simp

theorem ham_not {k : ℕ} (a : Fin k → Bool) : ham a (fun t => !a t) = k := by
  simp [ham, bitDist_not]

private theorem manhattan_move (g : Move) (p q : Vertex) :
    manhattan (latticePoint (move g p)) (latticePoint (move g q)) =
      manhattan (latticePoint p) (latticePoint q) := by
  have h := doubled_isometry p q g
  rw [doubled_eq_manhattan, doubled_eq_manhattan] at h
  omega

def padActions : OrbitActions (PVertex k) (PMove k) (padAdj k) where
  e g := ⟨pmove g, pmove g,
    fun p => by simp [pmove, move_invol], fun p => by simp [pmove, move_invol]⟩
  id := (BoxSmith.actions.id, fun _ => false)
  identity p := Prod.ext (BoxSmith.actions.identity p.1) (funext fun _ => Bool.false_xor _)
  comp g h := (BoxSmith.actions.comp g.1 h.1, fun t => xor (g.2 t) (h.2 t))
  compose g h p := Prod.ext (BoxSmith.actions.compose g.1 h.1 p.1)
    (funext fun _ => Bool.xor_assoc _ _ _)
  invol g p := by simp [pmove, move_invol]
  commute g h p := Prod.ext (move_commute g.1 h.1 p.1)
    (funext fun _ => Bool.xor_left_comm _ _ _)
  isometry g p q := by
    change manhattan (latticePoint (move g.1 p.1)) (latticePoint (move g.1 q.1)) +
        ham (fun t => xor (g.2 t) (p.2 t)) (fun t => xor (g.2 t) (q.2 t)) ≤ _ ↔ _
    rw [manhattan_move, ham_xor]
    rfl

private theorem orbit_padAdj {c : Vertex} (hc : admissible (BoxSmith.profile c)) (b : Fin k → Bool) :
    ∀ i j : PMove k, padAdj k ((padActions k).e i (c, b)) ((padActions k).e j (c, b)) := by
  intro i j
  have h := (adjacency_manhattan _ _).1 (orbit_adj hc i.1 j.1)
  have hh := ham_le (fun t => xor (i.2 t) (b t)) (fun t => xor (j.2 t) (b t))
  change manhattan (latticePoint (move i.1 c)) (latticePoint (move j.1 c)) +
    ham (fun t => xor (i.2 t) (b t)) (fun t => xor (j.2 t) (b t)) ≤ 18462 + k
  omega

/-- The padded box has nonacyclic barycentric subdivision. -/
theorem padded_subdivision_nonacyclic :
    ¬ (subdivision (cliqueComplex (padAdj k))).Acyclic := by
  classical
  let corner : PVertex k → Bool := fun p => cornerBit p.1
  let c : PVertex k := (lift origin (fun _ => false), fun _ => false)
  let n : PVertex k := (lift midpoint (fun _ => false), fun _ => false)
  have hc : corner c = true := decide_eq_true ((lift_corner _ _).2 origin_corner)
  have hn : corner n = false :=
    decide_eq_false (fun h => midpoint_not_corner ((lift_corner _ _).1 h))
  refine (padActions k).subdiv_nonacyclic_of_orbits corner c n hc hn
    (fun g p => cornerBit_invariant g.1 p.1)
    (orbit_padAdj k (lift_admissible _ _ origin_admissible) _)
    (orbit_padAdj k (lift_admissible _ _ midpoint_admissible) _) ?_
  intro p q hp hq
  have hp' : Zaremsky.corner (BoxSmith.profile p.1) := of_decide_eq_true hp
  have hq' : ¬ Zaremsky.corner (BoxSmith.profile q.1) := of_decide_eq_false hq
  have ht : ¬ ∀ g : Move, adjacent p.1 (move g q.1) := fun h =>
    hq' (corner_separation LastObstruction.fourier_rigidity _ _ hp'
      ((relative_adj_iff p.1 q.1).1 h))
  obtain ⟨g, hg⟩ := not_forall.mp ht
  refine ⟨(padActions k).id, (g, fun t => xor (!p.2 t) (q.2 t)), ?_⟩
  rw [(padActions k).identity]
  intro hadj
  change manhattan (latticePoint p.1) (latticePoint (move g q.1)) +
    ham p.2 (fun t => xor (xor (!p.2 t) (q.2 t)) (q.2 t)) ≤ 18462 + k at hadj
  simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hadj
  rw [ham_not] at hadj
  exact hg ((adjacency_manhattan _ _).2 (by omega))

theorem padded_box_nonacyclic : ¬ FiniteSupport.Acyclic (cliqueComplex (padAdj k)) :=
  fun h => padded_subdivision_nonacyclic k (finite_acyclic _ (subdivision_acyclic _ h))

/-! Embedding the padded box in `ℤⁿ`. -/

variable {k} {m : ℕ}

abbrev Coord (k m : ℕ) := Axis ⊕ Fin k ⊕ Fin m

def pad (p : PVertex k) : Coord k m → ℤ :=
  Sum.elim (latticePoint p.1) (Sum.elim (fun t => ((p.2 t).toNat : ℤ)) (fun _ => 0))

def unpad (a : Coord k m → ℤ) : PVertex k :=
  (clip (fun x => a (Sum.inl x)), fun t => decide (1 ≤ a (Sum.inr (Sum.inl t))))

theorem unpad_pad (p : PVertex k) : unpad (m := m) (pad p) = p := by
  refine Prod.ext (clip_retract p.1) (funext fun t => ?_)
  change decide (1 ≤ ((p.2 t).toNat : ℤ)) = p.2 t
  cases p.2 t <;> decide

def l1 {ι : Type} [Fintype ι] (a b : ι → ℤ) : ℤ := ∑ i, |a i - b i|

private theorem abs_eq_Δ (a b : ℤ) : |a - b| = Δ a b := by
  simp only [Δ, abs_eq_max_neg, neg_sub]

private theorem bit_abs (a b : Bool) : |(a.toNat : ℤ) - b.toNat| = bitDist a b := by
  cases a <;> cases b <;> decide

private theorem l1_split (a b : Coord k m → ℤ) :
    l1 a b = manhattan (fun x => a (Sum.inl x)) (fun x => b (Sum.inl x)) +
      (∑ t, |a (Sum.inr (Sum.inl t)) - b (Sum.inr (Sum.inl t))|) +
      ∑ t, |a (Sum.inr (Sum.inr t)) - b (Sum.inr (Sum.inr t))| := by
  simp only [l1, manhattan, Fintype.sum_sum_type, abs_eq_Δ, add_assoc]

theorem l1_pad (p q : PVertex k) :
    l1 (pad (m := m) p) (pad q) =
      manhattan (latticePoint p.1) (latticePoint q.1) + ham p.2 q.2 := by
  rw [l1_split]
  simp [pad, ham, bit_abs]

private theorem clipBit_le (a b : ℤ) :
    bitDist (decide (1 ≤ a)) (decide (1 ≤ b)) ≤ |a - b| := by
  by_cases ha : 1 ≤ a <;> by_cases hb : 1 ≤ b <;>
    simp [bitDist, ha, hb, abs_eq_max_neg] <;> omega

theorem l1_unpad (a b : Coord k m → ℤ) :
    manhattan (latticePoint (unpad a).1) (latticePoint (unpad b).1) +
      ham (unpad a).2 (unpad b).2 ≤ l1 a b := by
  rw [l1_split]
  have h1 := clip_nonexpanding (fun x => a (Sum.inl x)) (fun x => b (Sum.inl x))
  have h2 : ham (unpad a).2 (unpad b).2 ≤
      ∑ t, |a (Sum.inr (Sum.inl t)) - b (Sum.inr (Sum.inl t))| :=
    Finset.sum_le_sum fun t _ => clipBit_le _ _
  have h3 : (0 : ℤ) ≤ ∑ t, |a (Sum.inr (Sum.inr t)) - b (Sum.inr (Sum.inr t))| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact le_trans (add_le_add h1 h2) (by omega)

/-- A simplicial map of clique complexes from an edge-preserving vertex map. -/
def cliqueHom {V W : Type} {R : V → V → Prop} {S : W → W → Prop}
    (f : V → W) (h : ∀ a b, R a b → S (f a) (f b)) :
    Map (cliqueComplex R) (cliqueComplex S) where
  toFun := f
  face s _ hs x hx y hy := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact h a b (hs a ha b hb)

noncomputable section

private def coordEquiv (k m : ℕ) : Coord k m ≃ Fin (15943 + k + m) :=
  Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum (α := Axis), axis_count, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, add_assoc])

private def toFin (p : PVertex k) : Fin (15943 + k + m) → ℤ :=
  fun i => pad p ((coordEquiv k m).symm i)

private def fromFin (a : Fin (15943 + k + m) → ℤ) : PVertex k :=
  unpad (fun x => a (coordEquiv k m x))

private theorem l1_fin (a b : Coord k m → ℤ) :
    (∑ i, |a ((coordEquiv k m).symm i) - b ((coordEquiv k m).symm i)|) = l1 a b :=
  Equiv.sum_comp (coordEquiv k m).symm (fun x => |a x - b x|)

private def forward (k m : ℕ) :
    Map (cliqueComplex (padAdj k)) (manhattanRips (15943 + k + m) (18462 + k)) :=
  cliqueHom (toFin (m := m)) fun p q h => by
    simp only [toFin, l1_fin, l1_pad]
    push_cast
    exact h

private def backward (k m : ℕ) :
    Map (manhattanRips (15943 + k + m) (18462 + k)) (cliqueComplex (padAdj k)) :=
  cliqueHom (fromFin (m := m)) fun a b h => by
    have h' : (∑ i, |a i - b i|) ≤ ((18462 + k : ℕ) : ℤ) := h
    have he : (∑ i, |a i - b i|) = l1 (fun x => a (coordEquiv k m x))
        (fun x => b (coordEquiv k m x)) := by
      rw [← l1_fin]
      simp
    push_cast at h'
    exact le_trans (l1_unpad _ _) (he ▸ h')

private theorem back_forth (k m : ℕ) :
    Function.LeftInverse (backward k m).toFun (forward k m).toFun := by
  intro p
  change unpad (fun x => pad p ((coordEquiv k m).symm (coordEquiv k m x))) = p
  simp only [Equiv.symm_apply_apply]
  exact unpad_pad p

private theorem padded_lattice (k m : ℕ) :
    ¬ FiniteSupport.Acyclic (manhattanRips (15943 + k + m) (18462 + k)) := fun h =>
  padded_box_nonacyclic k (retract_acyclic (forward k m) (backward k m) (back_forth k m) h)

private theorem padded_lattice_noncontractible (k m : ℕ) :
    ¬ ContractibleSpace (WeakRealization (manhattanRips (15943 + k + m) (18462 + k))) := by
  intro hl
  have hb : ContractibleSpace (WeakRealization (cliqueComplex (padAdj k))) :=
    contractible_of_topological_retract (affine (forward k m)) (affine (backward k m))
      (affine_retract _ _ (back_forth k m)) hl
  have hc : ContractibleSpace (Realization (cliqueComplex (padAdj k))) :=
    (finiteRealizationHomeomorph (cliqueComplex (padAdj k))).contractibleSpace_iff.mpr hb
  exact padded_box_nonacyclic k
    (acyclic_of_contractible_realization ⟨PVertex k, cliqueComplex (padAdj k), inferInstance⟩ hc)

private theorem reindex {n r : ℕ} (hr : 18462 ≤ r) (hrn : r ≤ n + 2519) :
    ∃ k m, n = 15943 + k + m ∧ r = 18462 + k :=
  ⟨r - 18462, n - 15943 - (r - 18462), by omega, by omega⟩

/-- The full padding range `18462 ≤ r ≤ n + 2519` (which forces `n ≥ 15943`):
nonzero reduced mod-two homology. -/
theorem manhattanRips_nonacyclic {n r : ℕ} (hr : 18462 ≤ r)
    (hrn : r ≤ n + 2519) : ¬ FiniteSupport.Acyclic (manhattanRips n r) := by
  obtain ⟨k, m, rfl, rfl⟩ := reindex hr hrn
  exact padded_lattice k m

/-- The full padding range: the realization is not contractible. -/
theorem manhattanRips_not_contractible {n r : ℕ} (hr : 18462 ≤ r)
    (hrn : r ≤ n + 2519) : ¬ ContractibleSpace (WeakRealization (manhattanRips n r)) := by
  obtain ⟨k, m, rfl, rfl⟩ := reindex hr hrn
  exact padded_lattice_noncontractible k m

/-- Radius equal to dimension: the conjecture fails for every `n ≥ 18462`. -/
theorem manhattanRips_diagonal_not_contractible {n : ℕ} (hn : 18462 ≤ n) :
    ¬ ContractibleSpace (WeakRealization (manhattanRips n n)) :=
  manhattanRips_not_contractible hn (by omega)

theorem manhattanRips_diagonal_nonacyclic {n : ℕ} (hn : 18462 ≤ n) :
    ¬ FiniteSupport.Acyclic (manhattanRips n n) :=
  manhattanRips_nonacyclic hn (by omega)

#print axioms manhattanRips_nonacyclic
#print axioms manhattanRips_not_contractible
#print axioms manhattanRips_diagonal_not_contractible

end
end Zaremsky.Padding
