import Mathlib.Data.Fintype.BigOperators
import ZaremskyOrbitSmith
import ZaremskyFourier

/-!
The actual finite Manhattan box and its action. The two binary
coordinates of a square are represented by its first bit and parity.
-/
namespace Zaremsky.BoxSmith

open Zaremsky.Simplicial
open Zaremsky.Fourier

abbrev Label := {x : Word // x ∈ labels}
abbrev I := {x : Word // x ∈ labels ∧ interval x = true}
abbrev Q := {x : Word // x ∈ labels ∧ negative x = true}
abbrev Extent (x : I) := (w x.val).toNat
abbrev Vertex := ((x : I) → Fin (Extent x + 1)) × (Q → Bool) × (Q → Bool)
abbrev Move := Label × (Q → Bool)

noncomputable instance : Fintype Label := by
  classical
  exact Fintype.subtype labels.toFinset (fun a => by change a ∈ labels.toFinset ↔ a ∈ labels; simp)
noncomputable instance : Fintype I := by
  classical
  exact Fintype.subtype (labels.filter interval).toFinset (fun a => by
    change a ∈ (labels.filter interval).toFinset ↔ a ∈ labels ∧ interval a = true
    simp)
noncomputable instance : Fintype Q := by
  classical
  exact Fintype.subtype (labels.filter negative).toFinset (fun a => by
    change a ∈ (labels.filter negative).toFinset ↔ a ∈ labels ∧ negative a = true
    simp)

private theorem extent_nonneg (x : I) : 0 ≤ w x.val :=
  Int.le_of_lt ((interval_spec x.val).1 x.property.2).2

private theorem extent_cast (x : I) : (Extent x : Int) = w x.val :=
  Int.toNat_of_nonneg (extent_nonneg x)

noncomputable def profile (p : Vertex) : BoxPoint where
  pos x := if h : x ∈ labels ∧ interval x = true then (p.1 ⟨x,h⟩).val else 0
  tag x := if h : x ∈ labels ∧ negative x = true then p.2.2 ⟨x,h⟩ else false
  bounded := by
    intro x hx hi
    rw [dif_pos ⟨hx, hi⟩]
    have h := (p.1 ⟨x,hx,hi⟩).isLt
    constructor
    · exact Int.natCast_nonneg _
    · calc
        _ ≤ (Extent ⟨x,hx,hi⟩ : Int) := Int.ofNat_le.mpr (Nat.le_of_lt_succ h)
        _ = _ := extent_cast _

noncomputable def first (p : Vertex) (x : Word) : Bool :=
  if h : x ∈ labels ∧ negative x = true then p.2.1 ⟨x,h⟩ else false

noncomputable def lift (p : BoxPoint) (b : Q → Bool) : Vertex :=
  (fun x => ⟨(p.pos x.val).toNat, by
    have hb := p.bounded x.val x.property.1 x.property.2
    have hw := extent_cast x
    omega⟩, b, fun x => p.tag x.val)

@[simp] private theorem profile_pos (p : Vertex) (x : I) : (profile p).pos x.val = (p.1 x).val := by
  classical
  simp [profile, x.property]
@[simp] private theorem profile_tag (p : Vertex) (x : Q) : (profile p).tag x.val = p.2.2 x := by
  classical
  simp [profile, x.property]
@[simp] private theorem first_eq (p : Vertex) (x : Q) : first p x.val = p.2.1 x := by
  classical
  simp [first, x.property]

private theorem lift_pos (p : BoxPoint) (b : Q → Bool) (x : I) : (profile (lift p b)).pos x.val = p.pos x.val := by
  rw [profile_pos]
  exact Int.toNat_of_nonneg (p.bounded x.val x.property.1 x.property.2).1

@[simp] private theorem lift_tag (p : BoxPoint) (b : Q → Bool) (x : Q) :
    (profile (lift p b)).tag x.val = p.tag x.val := profile_tag _ _

private def zeroLabel : Label :=
  ⟨List.replicate 14 false, by
    simpa only [labels, List.length_replicate] using mem_words_of_length (List.replicate 14 false)⟩

private theorem dot_zero (x : Word) : dot zeroLabel.val x = false := by
  have h (n : Nat) (x : Word) : dot (List.replicate n false) x = false := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => cases x <;> simp [List.replicate_succ, dot, ih]
  exact h 14 x

private def refFin (x : I) (b : Bool) (p : Fin (Extent x+1)) : Fin (Extent x+1) :=
  if b then ⟨Extent x - p.val, by omega⟩ else p

private theorem refFin_cast (x : I) (b : Bool) (p : Fin (Extent x+1)) :
    ((refFin x b p).val : Int) = reflect b (w x.val) p.val := by
  cases b
  · rfl
  · have h : p.val ≤ Extent x := by omega
    simp only [refFin, reflect, if_true, Int.natCast_sub h, extent_cast]

private theorem refFin_chain (x : I) (a b : Bool) (p : Fin (Extent x+1)) :
    refFin x (xor a b) p = refFin x a (refFin x b p) := by
  cases a <;> cases b <;> try rfl
  apply Fin.ext
  change p.val = Extent x - (Extent x - p.val)
  omega

def move (g : Move) (p : Vertex) : Vertex :=
  (fun x => refFin x (dot g.1.val x.val) (p.1 x),
   fun x => xor (g.2 x) (p.2.1 x),
   fun x => xor (dot g.1.val x.val) (p.2.2 x))

private def idMove : Move := ⟨zeroLabel, fun _ => false⟩

theorem move_id (p : Vertex) : move idMove p = p := by
  apply Prod.ext
  · funext x
    change refFin x (dot zeroLabel.val x.val) (p.1 x) = p.1 x
    rw [dot_zero]
    rfl
  · apply Prod.ext
    · funext x
      change xor false (p.2.1 x) = p.2.1 x
      simp
    · funext x
      change xor (dot zeroLabel.val x.val) (p.2.2 x) = p.2.2 x
      rw [dot_zero]
      simp

private def compMove (g h : Move) : Move :=
  (⟨xorWord g.1.val h.1.val, by
      have hg := mem_words_length g.1.property
      have hh := mem_words_length h.1.property
      have he := (xorWord_length g.1.val h.1.val (hg.trans hh.symm)).trans hg
      simpa only [labels, he] using mem_words_of_length (xorWord g.1.val h.1.val)⟩,
    fun x => xor (g.2 x) (h.2 x))

private theorem dot_xor (g h : Label) (x : Word) :
    dot (xorWord g.val h.val) x = xor (dot g.val x) (dot h.val x) := by
  have h' := chi_xorWord x g.val h.val ((mem_words_length g.property).trans (mem_words_length h.property).symm)
  unfold χ sgn at h'
  cases ha : dot g.val x <;> cases hb : dot h.val x <;>
    cases hc : dot (xorWord g.val h.val) x <;> simp_all

theorem move_comp (g h : Move) (p : Vertex) : move (compMove g h) p = move g (move h p) := by
  apply Prod.ext
  · funext x
    change refFin x (dot (xorWord g.1.val h.1.val) x.val) (p.1 x) =
      refFin x (dot g.1.val x.val) (refFin x (dot h.1.val x.val) (p.1 x))
    rw [dot_xor, refFin_chain]
  · apply Prod.ext
    · funext x
      exact Bool.xor_assoc _ _ _
    · funext x
      change xor (dot (xorWord g.1.val h.1.val) x.val) (p.2.2 x) =
        xor (dot g.1.val x.val) (xor (dot h.1.val x.val) (p.2.2 x))
      rw [dot_xor, Bool.xor_assoc]

theorem move_invol (g : Move) (p : Vertex) : move g (move g p) = p := by
  apply Prod.ext
  · funext x
    change refFin x (dot g.1.val x.val) (refFin x (dot g.1.val x.val) (p.1 x)) = p.1 x
    rw [← refFin_chain, Bool.xor_self]
    rfl
  · apply Prod.ext <;> funext x
    · change xor (g.2 x) (xor (g.2 x) (p.2.1 x)) = p.2.1 x
      rw [← Bool.xor_assoc, Bool.xor_self]
      simp
    · change xor (dot g.1.val x.val) (xor (dot g.1.val x.val) (p.2.2 x)) = p.2.2 x
      rw [← Bool.xor_assoc, Bool.xor_self]
      simp

theorem move_commute (g h : Move) (p : Vertex) : move g (move h p) = move h (move g p) := by
  apply Prod.ext
  · funext x
    change refFin x (dot g.1.val x.val) (refFin x (dot h.1.val x.val) (p.1 x)) =
      refFin x (dot h.1.val x.val) (refFin x (dot g.1.val x.val) (p.1 x))
    rw [← refFin_chain, ← refFin_chain, Bool.xor_comm]
  · apply Prod.ext <;> funext x
    · exact Bool.xor_left_comm _ _ _
    · exact Bool.xor_left_comm _ _ _


/-- Doubled Manhattan distance; the zero relative character fixes the
given representatives rather than taking an orbit maximum. -/
noncomputable def doubled (p q : Vertex) : Int :=
  rawDistance₂ (profile p) (profile q) zeroLabel.val (first p) (first q)

def adjacent (p q : Vertex) : Prop := doubled p q ≤ 2 * r₀

private theorem reflect_false (W a : Int) : reflect false W a = a := rfl

private theorem moved_pos (g : Move) (p : Vertex) (x : I) :
    (profile (move g p)).pos x.val = reflect (dot g.1.val x.val) (w x.val) ((profile p).pos x.val) := by
  rw [profile_pos, profile_pos]
  exact refFin_cast _ _ _

private theorem moved_tag (g : Move) (p : Vertex) (x : Q) :
    (profile (move g p)).tag x.val = xor (dot g.1.val x.val) ((profile p).tag x.val) := by
  rw [profile_tag, profile_tag]
  rfl

private theorem moved_first (g : Move) (p : Vertex) (x : Q) :
    first (move g p) x.val = xor (g.2 x) (first p x.val) := by
  rw [first_eq, first_eq]
  rfl

theorem doubled_move (p q : Vertex) (g : Move) :
    doubled p (move g q) =
      rawDistance₂ (profile p) (profile q) g.1.val (first p) (first (move g q)) := by
  unfold doubled rawDistance₂
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  by_cases hi : interval x = true
  · simp only [rawCost₂, hi, if_true, dot_zero, reflect_false]
    exact congrArg (fun v : Int => 2 * Δ ((profile p).pos x) v)
      (moved_pos g q (⟨x,hx,hi⟩ : I))
  · by_cases hn : negative x = true
    · simp only [rawCost₂, hi, hn, Bool.false_eq_true, if_false, if_true, dot_zero, Bool.xor_false]
      rw [moved_tag g q (⟨x,hx,hn⟩ : Q), Bool.xor_comm (dot g.1.val x)]
    · simp [rawCost₂, hi, hn]

private theorem delta_reflect (b : Bool) (W A B : Int) :
    Δ (reflect b W A) (reflect b W B) = Δ A B := by
  cases b <;> simp [Δ, reflect, max_comm]

private theorem square_shift :
    ∀ a b u v g h : Bool,
      bitDist (xor g a) (xor g b) +
        bitDist (xor (xor g a) (xor h u)) (xor (xor g b) (xor h v)) =
      bitDist a b + bitDist (xor a u) (xor b v) := by decide

theorem doubled_isometry (p q : Vertex) (g : Move) :
    doubled (move g p) (move g q) = doubled p q := by
  unfold doubled rawDistance₂
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  by_cases hi : interval x = true
  · simp only [rawCost₂, hi, if_true, dot_zero, reflect_false]
    let k : I := ⟨x,hx,hi⟩
    rw [moved_pos g p k, moved_pos g q k, delta_reflect]
  · by_cases hn : negative x = true
    · simp only [rawCost₂, hi, hn, Bool.false_eq_true, if_false, if_true, dot_zero, Bool.xor_false]
      let k : Q := ⟨x,hx,hn⟩
      rw [moved_first g p k, moved_first g q k, moved_tag g p k, moved_tag g q k, square_shift]
    · simp [rawCost₂, hi, hn]

def actions : OrbitActions Vertex Move adjacent where
  e g := ⟨move g, move g, move_invol g, move_invol g⟩
  id := idMove
  identity := move_id
  comp := compMove
  compose := move_comp
  invol := move_invol
  commute := move_commute
  isometry i a b := by
    change doubled (move i a) (move i b) ≤ _ ↔ doubled a b ≤ _
    rw [doubled_isometry]

/-- Actual compatibility is equivalent to the exact orbit distance
test in the finite Fourier reduction. -/
theorem relative_adj_iff (p q : Vertex) :
    (∀ g : Move, adjacent p (move g q)) ↔ compatible (profile p) (profile q) := by
  classical
  constructor
  · intro h g hg
    let m : Move := ⟨⟨g,hg⟩, fun x => xor (!(first p x.val)) (q.2.1 x)⟩
    have hm := h m
    change doubled p (move m q) ≤ _ at hm
    rw [doubled_move] at hm
    have he : rawDistance₂ (profile p) (profile q) g (first p) (first (move m q)) =
        distance₂ (profile p) (profile q) g := by
      unfold rawDistance₂ distance₂
      apply congrArg List.sum
      apply List.map_congr_left
      intro x hx
      by_cases hi : interval x = true
      · simp [rawCost₂, cost₂, hi]
      · by_cases hn : negative x = true
        · let k : Q := ⟨x,hx,hn⟩
          have hfirst : first (move m q) x = !(first p x) := by
            rw [moved_first m q k, first_eq q k]
            change xor (xor (!(first p x)) (q.2.1 k)) (q.2.1 k) = !(first p x)
            rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
          simp only [rawCost₂, cost₂, hi, hn, Bool.false_eq_true, if_false, if_true, hfirst]
          exact square_attains_by_flip _ _ _
        · simp [rawCost₂, cost₂, hi, hn]
    rw [← he]
    exact hm
  · intro h g
    change doubled p (move g q) ≤ _
    rw [doubled_move]
    exact le_trans ((relative_maximum (profile p) (profile q) g.1.val
      (first p)).1 (first (move g q))) (h g.1.val g.1.property)

theorem orbit_adj {p : Vertex} (h : admissible (profile p)) :
    ∀ i j : Move, adjacent (move i p) (move j p) := by
  intro i j
  have hh := (relative_adj_iff p p).2 h (compMove i j)
  rw [move_comp] at hh
  have hi := (actions.isometry i p (move i (move j p))).2 hh
  change adjacent (move i p) (move i (move i (move j p))) at hi
  simpa only [move_invol] using hi

noncomputable def cornerBit (p : Vertex) : Bool := by
  classical exact decide (corner (profile p))

private theorem corner_iff_coords (p : Vertex) :
    corner (profile p) ↔ ∀ x : I, ((p.1 x).val : Int) = 0 ∨
      ((p.1 x).val : Int) = w x.val := by
  constructor
  · intro h x
    have hh := h x.val x.property.1 x.property.2
    rwa [profile_pos] at hh
  · intro h x hx hi
    have hh := h ⟨x,hx,hi⟩
    rwa [← profile_pos] at hh

private theorem corner_move_forward (g : Move) (p : Vertex) :
    corner (profile p) → corner (profile (move g p)) := by
  intro h x hx hi
  let k : I := ⟨x,hx,hi⟩
  have hh := h x hx hi
  rw [moved_pos g p k]
  change reflect (dot g.1.val x) (w x) ((profile p).pos x) = 0 ∨
    reflect (dot g.1.val x) (w x) ((profile p).pos x) = w x
  unfold reflect
  split <;> omega

theorem cornerBit_invariant (g : Move) (p : Vertex) :
    cornerBit (move g p) = cornerBit p := by
  have he : corner (profile (move g p)) ↔ corner (profile p) := by
    constructor
    · intro h
      have hh := corner_move_forward g (move g p) h
      rwa [move_invol] at hh
    · exact corner_move_forward g p
  unfold cornerBit
  simp [he]

private theorem lift_admissible (p : BoxPoint) (b : Q → Bool) (hp : admissible p) :
    admissible (profile (lift p b)) := by
  intro g hg
  have he : distance₂ (profile (lift p b)) (profile (lift p b)) g = distance₂ p p g := by
    unfold distance₂
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    by_cases hi : interval x = true
    · simp only [cost₂, hi, if_true, lift_pos p b (⟨x,hx,hi⟩ : I)]
    · by_cases hn : negative x = true
      · simp only [cost₂, hi, hn, Bool.false_eq_true, if_false, if_true, lift_tag p b (⟨x,hx,hn⟩ : Q)]
      · simp [cost₂, hi, hn]
  rw [he]
  exact hp g hg

private theorem lift_corner (p : BoxPoint) (b : Q → Bool) : corner (profile (lift p b)) ↔ corner p := by
  constructor <;> intro h x hx hi
  · have he := h x hx hi
    rwa [lift_pos p b (⟨x,hx,hi⟩ : I)] at he
  · rw [lift_pos p b (⟨x,hx,hi⟩ : I)]
    exact h x hx hi

/-- The original finite Manhattan box has a nonacyclic subdivision,
conditional on Fourier rigidity alone. The commuting actions, capped
distances, the two fixed components and Smith are all instantiated. -/
theorem box_subdivision_nonacyclic (rigid : FourierRigidity) :
    ¬ (subdivision (cliqueComplex adjacent)).Acyclic := by
  classical
  let c := lift origin (fun _ => false)
  let n := lift midpoint (fun _ => false)
  have hc : cornerBit c = true := decide_eq_true ((lift_corner _ _).2 origin_corner)
  have hn : cornerBit n = false := decide_eq_false (fun h => midpoint_not_corner ((lift_corner _ _).1 h))
  refine actions.subdiv_nonacyclic_of_orbits cornerBit c n hc hn cornerBit_invariant
    (orbit_adj (lift_admissible _ _ origin_admissible))
    (orbit_adj (lift_admissible _ _ midpoint_admissible)) ?_
  intro p q hp hq
  have hp' : corner (profile p) := of_decide_eq_true hp
  have hq' : ¬ corner (profile q) := of_decide_eq_false hq
  have ht : ¬ ∀ g : Move, adjacent p (move g q) := fun h =>
    hq' (corner_separation rigid _ _ hp' ((relative_adj_iff p q).1 h))
  obtain ⟨i,hi⟩ := not_forall.mp ht
  exact ⟨idMove, i, by simpa only [actions, Equiv.coe_fn_mk, move_id] using hi⟩

#print axioms box_subdivision_nonacyclic


abbrev Axis := I ⊕ (Q × Bool)
abbrev Lattice := Axis → Int

def latticePoint (p : Vertex) : Lattice
  | Sum.inl i => (p.1 i).val
  | Sum.inr (q,false) => (p.2.1 q).toNat
  | Sum.inr (q,true) => (xor (p.2.1 q) (p.2.2 q)).toNat

private theorem clamp_bounds (W a : Int) (hW : 0 ≤ W) :
    0 ≤ clamp 0 W a ∧ clamp 0 W a ≤ W := by
  unfold clamp
  omega

private def clipPos (a : Lattice) (i : I) : Fin (Extent i+1) :=
  ⟨(clamp 0 (w i.val) (a (Sum.inl i))).toNat, by
    have hw := extent_cast i
    have hc := clamp_bounds (w i.val) (a (Sum.inl i)) (extent_nonneg i)
    omega⟩

private def clipBit (a : Int) : Bool := decide (1 ≤ a)

def clip (a : Lattice) : Vertex :=
  (fun i => clipPos a i, fun q => clipBit (a (Sum.inr (q,false))),
    fun q => xor (clipBit (a (Sum.inr (q,false)))) (clipBit (a (Sum.inr (q,true)))))

def width : Axis → Int
  | Sum.inl i => w i.val
  | Sum.inr _ => 1

private theorem clipBit_val (a : Int) : ((clipBit a).toNat : Int) = clamp 0 1 a := by
  by_cases h : 1 ≤ a <;> (simp [clipBit, h, clamp]; try omega)

theorem lattice_clip_coordinates (a : Lattice) (i : Axis) :
    latticePoint (clip a) i = clamp 0 (width i) (a i) := by
  rcases i with i | ⟨q,b⟩
  · change ((clamp 0 (w i.val) (a (Sum.inl i))).toNat : Int) = _
    exact Int.toNat_of_nonneg (clamp_bounds _ _ (extent_nonneg i)).1
  · cases b
    · apply clipBit_val
    · change ((xor (clipBit (a (Sum.inr (q,false))))
        (xor (clipBit (a (Sum.inr (q,false)))) (clipBit (a (Sum.inr (q,true)))))).toNat : Int) = _
      rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      exact clipBit_val _

theorem lattice_bounds (p : Vertex) (i : Axis) :
    0 ≤ latticePoint p i ∧ latticePoint p i ≤ width i := by
  rcases i with i | ⟨q,b⟩
  · change (0 : Int) ≤ (p.1 i).val ∧ ((p.1 i).val : Int) ≤ w i.val
    rw [← extent_cast i]
    exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ (p.1 i).isLt)⟩
  · cases b
    · change (0 : Int) ≤ (p.2.1 q).toNat ∧ ((p.2.1 q).toNat : Int) ≤ 1
      cases p.2.1 q <;> decide
    · change (0 : Int) ≤ (xor (p.2.1 q) (p.2.2 q)).toNat ∧
        ((xor (p.2.1 q) (p.2.2 q)).toNat : Int) ≤ 1
      cases xor (p.2.1 q) (p.2.2 q) <;> decide

theorem latticePoint_injective : Function.Injective latticePoint := by
  intro p q h
  apply Prod.ext
  · funext i
    apply Fin.ext
    have he := congrFun h (Sum.inl i)
    change ((p.1 i).val : Int) = (q.1 i).val at he
    exact Int.ofNat_inj.mp he
  · apply Prod.ext
    · funext i
      have he := congrFun h (Sum.inr (i,false))
      change ((p.2.1 i).toNat : Int) = (q.2.1 i).toNat at he
      cases hp : p.2.1 i <;> cases hq : q.2.1 i <;> simp_all
    · funext i
      have h₀ := congrFun h (Sum.inr (i,false))
      have h₁ := congrFun h (Sum.inr (i,true))
      change ((p.2.1 i).toNat : Int) = (q.2.1 i).toNat at h₀
      change ((xor (p.2.1 i) (p.2.2 i)).toNat : Int) =
        (xor (q.2.1 i) (q.2.2 i)).toNat at h₁
      cases hp : p.2.1 i <;> cases hq : q.2.1 i <;>
        cases hp' : p.2.2 i <;> cases hq' : q.2.2 i <;> simp_all

/-- Coordinate clipping fixes every point of the finite box. -/
theorem clip_retract (p : Vertex) : clip (latticePoint p) = p := by
  apply latticePoint_injective
  funext i
  rw [lattice_clip_coordinates, clamp_retract (lattice_bounds p i).1 (lattice_bounds p i).2]

open scoped BigOperators in
noncomputable def manhattan (p q : Lattice) : Int :=
  ∑ i : Axis, Δ (p i) (q i)

theorem clip_nonexpanding (p q : Lattice) :
    manhattan (latticePoint (clip p)) (latticePoint (clip q)) ≤ manhattan p q := by
  unfold manhattan
  apply Finset.sum_le_sum
  intro i _
  rw [lattice_clip_coordinates, lattice_clip_coordinates]
  exact clamp_nonexpanding 0 (width i) (p i) (q i)

private theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih,
      List.Nodup.map (fun _ _ h => (List.cons.inj h).2) ih, ?_⟩
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    intro he; cases he

theorem axis_count : Fintype.card Axis = 15943 := by
  classical
  have hi : Fintype.card I = (labels.filter interval).length := by
    rw [Fintype.card_of_subtype (labels.filter interval).toFinset (by intro x; simp)]
    exact List.toFinset_card_of_nodup ((words_nodup 14).filter _)
  have hq : Fintype.card Q = (labels.filter negative).length := by
    rw [Fintype.card_of_subtype (labels.filter negative).toFinset (by intro x; simp)]
    exact List.toFinset_card_of_nodup ((words_nodup 14).filter _)
  have h := box_constants.2.2.2.1
  change (labels.filter interval).length + 2 * (labels.filter negative).length = 15943 at h
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, hi, hq]
  omega

#print axioms clip_retract
#print axioms clip_nonexpanding
#print axioms axis_count


open scoped BigOperators

private theorem list_sum_filter (l : List Word) (test : Word → Bool) (f : Word → Int) :
    (l.map (fun x => if test x then f x else 0)).sum = ((l.filter test).map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : test x <;> simp [h, ih]

private theorem list_sum_zip (l : List Word) (f g : Word → Int) :
    (l.map (fun x => 2*(f x + g x))).sum = 2*((l.map f).sum + (l.map g).sum) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem bit_delta (a b : Bool) : Δ a.toNat b.toNat = bitDist a b := by
  cases a <;> cases b <;> decide

private theorem label_axis_sum (f : Word → Int) :
    (∑ i : I, f i.val) = ((labels.filter interval).map f).sum := by
  classical
  let pred := fun x => x ∈ labels ∧ interval x = true
  have H : ∀ x, x ∈ (labels.filter interval).toFinset ↔ pred x := by
    intro x
    simp [pred]
  rw [← Finset.sum_subtype (labels.filter interval).toFinset H]
  exact List.sum_toFinset f (show (labels.filter interval).Nodup from (words_nodup 14).filter _)

private theorem label_square_sum (f : Word → Int) :
    (∑ q : Q, f q.val) = ((labels.filter negative).map f).sum := by
  classical
  let pred := fun x => x ∈ labels ∧ negative x = true
  have H : ∀ x, x ∈ (labels.filter negative).toFinset ↔ pred x := by
    intro x
    simp [pred]
  rw [← Finset.sum_subtype (labels.filter negative).toFinset H]
  exact List.sum_toFinset f (show (labels.filter negative).Nodup from (words_nodup 14).filter _)

private noncomputable def axesDist (p q : Vertex) (x : Word) : Int := Δ ((profile p).pos x) ((profile q).pos x)
private noncomputable def squaresDist (p q : Vertex) (x : Word) : Int :=
  bitDist (first p x) (first q x) +
    bitDist (xor (first p x) ((profile p).tag x)) (xor (first q x) ((profile q).tag x))

theorem doubled_eq_manhattan (p q : Vertex) :
    doubled p q = 2 * manhattan (latticePoint p) (latticePoint q) := by
  classical
  have hi : (∑ i : I, Δ (latticePoint p (Sum.inl i)) (latticePoint q (Sum.inl i))) =
      ∑ i : I, axesDist p q i.val := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [axesDist, profile_pos]
    rfl
  have hq : (∑ i : Q × Bool, Δ (latticePoint p (Sum.inr i)) (latticePoint q (Sum.inr i))) =
      ∑ j : Q, squaresDist p q j.val := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Fintype.sum_bool]
    simp only [squaresDist, first_eq, profile_tag, latticePoint, bit_delta]
    rw [add_comm]
  unfold manhattan
  rw [Fintype.sum_sum_type, hi, hq, label_axis_sum, label_square_sum]
  rw [← list_sum_filter, ← list_sum_filter, ← list_sum_zip]
  unfold doubled rawDistance₂
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _hx
  by_cases hi : interval x = true
  · have hn : ¬ negative x = true := by
      intro h
      have ha := ((interval_spec x).1 hi).2
      have hb := (negative_spec x).1 h
      omega
    simp [rawCost₂, hi, hn, axesDist, dot_zero, reflect]
  · by_cases hn : negative x = true
    · simp [rawCost₂, hi, hn, squaresDist, dot_zero]
    · simp [rawCost₂, hi, hn]

theorem adjacency_manhattan (p q : Vertex) : adjacent p q ↔
    manhattan (latticePoint p) (latticePoint q) ≤ 18462 := by
  unfold adjacent
  rw [doubled_eq_manhattan, box_constants.2.2.2.2]
  omega

#print axioms doubled_eq_manhattan
#print axioms adjacency_manhattan


def latticeAdj (a b : Lattice) : Prop := manhattan a b ≤ 18462

theorem original_manhattan_box_subdivision_nonacyclic (rigid : FourierRigidity) :
    ¬ (subdivision (cliqueComplex (fun p q : Vertex =>
      latticeAdj (latticePoint p) (latticePoint q)))).Acyclic := by
  have he : (fun p q : Vertex => latticeAdj (latticePoint p) (latticePoint q)) = adjacent := by
    funext p q
    exact propext (adjacency_manhattan p q).symm
  rw [he]
  exact box_subdivision_nonacyclic rigid

theorem embedding_preserves_edges (p q : Vertex) (h : adjacent p q) :
    latticeAdj (latticePoint p) (latticePoint q) :=
  (adjacency_manhattan p q).1 h

theorem clipping_preserves_edges (p q : Lattice) (h : latticeAdj p q) :
    adjacent (clip p) (clip q) :=
  (adjacency_manhattan (clip p) (clip q)).2 (le_trans (clip_nonexpanding p q) h)

noncomputable def imageC {V W : Type} (f : V → W) (a : Finset V) : Finset W :=
  @Finset.image V W (Classical.decEq W) f a

private theorem imageC_mem {V W : Type} (f : V → W) (s : Finset V) (b : W) :
    b ∈ imageC f s ↔ ∃ a ∈ s, f a = b := by
  letI : DecidableEq W := Classical.decEq W
  exact Finset.mem_image

private theorem imageC_subset {V W : Type} (f : V → W) {s t : Finset V}
    (h : s ⊆ t) : imageC f s ⊆ imageC f t := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := (imageC_mem f s b).mp hb
  exact (imageC_mem f t _).mpr ⟨a,h ha,rfl⟩

private theorem imageC_left_inverse {V W : Type} (f : V → W) (g : W → V)
    (h : ∀ a, g (f a) = a) (s : Finset V) : imageC g (imageC f s) = s := by
  ext b
  constructor
  · intro hb
    obtain ⟨a,ha,rfl⟩ := (imageC_mem g _ _).mp hb
    obtain ⟨c,hc,rfl⟩ := (imageC_mem f _ _).mp ha
    rwa [h]
  · intro hb
    exact (imageC_mem g _ _).mpr ⟨f b, (imageC_mem f _ _).mpr ⟨b,hb,rfl⟩, h b⟩

noncomputable def cliqueMap {V W : Type} {R : V → V → Prop} {S : W → W → Prop}
    (f : V → W) (h : ∀ a b, R a b → S (f a) (f b)) :
    NonemptyFace (cliqueComplex R) → NonemptyFace (cliqueComplex S) :=
  fun a => ⟨imageC f a.val, by
    intro x hx y hy
    obtain ⟨r,hr,rfl⟩ := (imageC_mem f a.val x).mp hx
    obtain ⟨s,hs,rfl⟩ := (imageC_mem f a.val y).mp hy
    exact h r s (a.property.1 r hr s hs),
    by obtain ⟨x,hx⟩ := a.property.2
       exact ⟨f x,(imageC_mem f a.val _).mpr ⟨x,hx,rfl⟩⟩⟩

noncomputable def embedClique (a : NonemptyFace (cliqueComplex adjacent)) :
    NonemptyFace (cliqueComplex latticeAdj) :=
  cliqueMap latticePoint embedding_preserves_edges a

noncomputable def clipClique (a : NonemptyFace (cliqueComplex latticeAdj)) :
    NonemptyFace (cliqueComplex adjacent) :=
  cliqueMap clip clipping_preserves_edges a

theorem clipClique_retract (a : NonemptyFace (cliqueComplex adjacent)) :
    clipClique (embedClique a) = a := by
  classical
  apply Subtype.ext
  change imageC clip (imageC latticePoint a.val) = a.val
  exact imageC_left_inverse latticePoint clip clip_retract _

theorem embedClique_monotone {a b : NonemptyFace (cliqueComplex adjacent)}
    (h : a.val ⊆ b.val) : (embedClique a).val ⊆ (embedClique b).val := by
  classical
  change imageC _ a.val ⊆ imageC _ b.val
  exact imageC_subset _ h

theorem clipClique_monotone {a b : NonemptyFace (cliqueComplex latticeAdj)}
    (h : a.val ⊆ b.val) : (clipClique a).val ⊆ (clipClique b).val := by
  classical
  change imageC _ a.val ⊆ imageC _ b.val
  exact imageC_subset _ h

theorem map_flags {V W : Type} {R : V → V → Prop} {S : W → W → Prop}
    (f : V → W) (h : ∀ a b, R a b → S (f a) (f b))
    (a : Finset V) (ha : (flags R).face a) : (flags S).face (imageC f a) := by
  intro x hx y hy
  obtain ⟨r,hr,rfl⟩ := (imageC_mem f a x).mp hx
  obtain ⟨s,hs,rfl⟩ := (imageC_mem f a y).mp hy
  exact (ha r hr s hs).imp (h r s) (h s r)

/-- The clipping and embedding maps give an actual simplicial
retraction of the subdivisions, not just a metric inequality. -/
theorem subdivision_retraction :
    (∀ a, (subdivision (cliqueComplex adjacent)).face a →
      (subdivision (cliqueComplex latticeAdj)).face (imageC embedClique a)) ∧
    (∀ b, (subdivision (cliqueComplex latticeAdj)).face b →
      (subdivision (cliqueComplex adjacent)).face (imageC clipClique b)) ∧
    ∀ a : Finset (NonemptyFace (cliqueComplex adjacent)),
      imageC clipClique (imageC embedClique a) = a := by
  let R : NonemptyFace (cliqueComplex adjacent) → NonemptyFace (cliqueComplex adjacent) → Prop :=
    fun a b => a.val ⊆ b.val
  let S : NonemptyFace (cliqueComplex latticeAdj) → NonemptyFace (cliqueComplex latticeAdj) → Prop :=
    fun a b => a.val ⊆ b.val
  refine ⟨map_flags (R := R) (S := S) embedClique (fun _ _ h => embedClique_monotone h),
    map_flags (R := S) (S := R) clipClique (fun _ _ h => clipClique_monotone h), ?_⟩
  exact imageC_left_inverse embedClique clipClique clipClique_retract

#print axioms original_manhattan_box_subdivision_nonacyclic
#print axioms subdivision_retraction

end Zaremsky.BoxSmith
