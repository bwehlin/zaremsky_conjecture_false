import ZaremskySimplicialComplex
import ZaremskySmithBasis
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
The finite augmented simplicial chain complex over F₂. Its degree n
basis is the faces with n vertices; degree 0 is the empty face.
The boundary is recorded by coefficients rather than orientation,
which is unnecessary in characteristic two.
-/
namespace Zaremsky.Simplicial

open scoped BigOperators

namespace Complex
variable {V : Type} [Finite V] (K : Complex V)

abbrev Face (n : Nat) := {s : Finset V // K.face s ∧ s.card = n}
abbrev Vec (n : Nat) := K.Face n → ZMod 2

noncomputable local instance (n : Nat) : Fintype (K.Face n) := by
  classical
  letI := Fintype.ofFinite V
  exact Subtype.fintype _

noncomputable def d (n : Nat) (v : K.Vec (n+1)) : K.Vec n := by
  classical
  exact fun a => ∑ b : K.Face (n+1), if a.val ⊆ b.val then v b else 0

theorem d_zero (n : Nat) : K.d n 0 = 0 := by
  classical
  ext a
  simp [d]

theorem d_add (n : Nat) (x y : K.Vec (n+1)) : K.d n (x+y) = K.d n x + K.d n y := by
  classical
  ext a
  simp only [d, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split <;> simp

omit [Finite V] in
private theorem middle_two {n : Nat} (a : K.Face n) (c : K.Face (n+2))
    (hac : a.val ⊆ c.val) :
    ∃ b₁ b₂ : K.Face (n+1), b₁ ≠ b₂ ∧
      ∀ b : K.Face (n+1), (a.val ⊆ b.val ∧ b.val ⊆ c.val) ↔ b = b₁ ∨ b = b₂ := by
  classical
  have hcard : (c.val \ a.val).card = 2 := by
    rw [Finset.card_sdiff_of_subset hac, c.property.2, a.property.2]
    omega
  obtain ⟨u, v, huv, huveq⟩ := Finset.card_eq_two.mp hcard
  have hu : u ∈ c.val ∧ u ∉ a.val := Finset.mem_sdiff.mp (by simp [huveq])
  have hv : v ∈ c.val ∧ v ∉ a.val := Finset.mem_sdiff.mp (by simp [huveq])
  have hsu : insert u a.val ⊆ c.val := Finset.insert_subset hu.1 hac
  have hsv : insert v a.val ⊆ c.val := Finset.insert_subset hv.1 hac
  let bu : K.Face (n+1) := ⟨insert u a.val, K.down c.property.1 hsu,
    by rw [Finset.card_insert_of_notMem hu.2, a.property.2]⟩
  let bv : K.Face (n+1) := ⟨insert v a.val, K.down c.property.1 hsv,
    by rw [Finset.card_insert_of_notMem hv.2, a.property.2]⟩
  refine ⟨bu,bv,?_, ?_⟩
  · intro h
    have he := congrArg Subtype.val h
    change insert u a.val = insert v a.val at he
    have hu' : u ∈ insert u a.val := Finset.mem_insert_self _ _
    rw [he] at hu'
    exact (Finset.mem_insert.mp hu').elim huv hu.2
  · intro b
    constructor
    · rintro ⟨hab, hbc⟩
      have hbcard : (b.val \ a.val).card = 1 := by
        rw [Finset.card_sdiff_of_subset hab, b.property.2, a.property.2]
        omega
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hbcard
      have hxb : x ∈ b.val ∧ x ∉ a.val := Finset.mem_sdiff.mp (by simp [hx])
      have hxc : x ∈ c.val \ a.val := Finset.mem_sdiff.mpr ⟨hbc hxb.1, hxb.2⟩
      rw [huveq] at hxc
      have he : b.val = insert x a.val := by
        symm
        apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hxb.1 hab)
        rw [Finset.card_insert_of_notMem hxb.2, b.property.2, a.property.2]
      rcases Finset.mem_insert.mp hxc with rfl | h
      · exact Or.inl (Subtype.ext he)
      · have hh : x = v := Finset.mem_singleton.mp h
        subst x
        exact Or.inr (Subtype.ext he)
    · rintro (rfl | rfl)
      · exact ⟨Finset.subset_insert _ _, hsu⟩
      · exact ⟨Finset.subset_insert _ _, hsv⟩

/-- The two intermediate faces cancel at every codimension-two incidence. -/
theorem dd (n : Nat) (x : K.Vec (n+2)) : K.d n (K.d (n+1) x) = 0 := by
  classical
  ext a
  change (∑ b : K.Face (n+1),
    if a.val ⊆ b.val then (∑ c : K.Face (n+2), if b.val ⊆ c.val then x c else 0) else 0) = 0
  calc
    _ = ∑ b : K.Face (n+1), ∑ c : K.Face (n+2),
        if a.val ⊆ b.val ∧ b.val ⊆ c.val then x c else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a.val ⊆ b.val <;> simp [h]
    _ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro c _
      by_cases h : a.val ⊆ c.val
      · obtain ⟨b₁,b₂,hne,hm⟩ := K.middle_two a c h
        simp_rw [hm]
        rw [← Finset.sum_filter]
        have hf : (Finset.univ.filter (fun b : K.Face (n+1) => b = b₁ ∨ b = b₂)) = {b₁,b₂} := by
          ext b
          simp
        rw [hf, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
        rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      · apply Finset.sum_eq_zero
        intro b _
        rw [ite_eq_right (fun hab => h (hab.1.trans hab.2))]

#print axioms dd
open Zaremsky.Smith

/-- An admissible permutation of simplices: any face of a simplex
fixed setwise is itself fixed setwise. -/
structure Involution (K : Complex V) where
  e : ∀ n, K.Face n ≃ K.Face n
  invol : ∀ n a, e n (e n a) = a
  order : ∀ {n m} (a : K.Face n) (b : K.Face m),
    (e n a).val ⊆ (e m b).val ↔ a.val ⊆ b.val
  adm : ∀ {n m} {a : K.Face n} {b : K.Face m},
    a.val ⊆ b.val → e m b = b → e n a = a

noncomputable def Involution.basis (g : K.Involution) : BasisInvolution where
  Face := K.Face
  g n := g.e n
  invol := g.invol
  key n a := (Fintype.equivFin (K.Face n) a).val
  key_inj := by
    intro n a b h
    exact (Fintype.equivFin (K.Face n)).injective (Fin.ext h)

def ofBit (b : Bool) : ZMod 2 := if b then 1 else 0
def toBit (x : ZMod 2) : Bool := decide (x = 1)

@[simp] theorem bit_roundtrip : ∀ x : ZMod 2, ofBit (toBit x) = x := by decide
@[simp] theorem zmod_roundtrip : ∀ b : Bool, toBit (ofBit b) = b := by decide
@[simp] theorem ofBit_xor : ∀ a b : Bool, ofBit (xor a b) = ofBit a + ofBit b := by decide
@[simp] theorem ofBit_false : ofBit false = 0 := rfl
@[simp] theorem toBit_zero : toBit 0 = false := by decide

theorem Involution.d_equivariant (g : K.Involution) (n : Nat) (v : K.Vec (n+1)) :
    K.d n (fun b => v (g.e (n+1) b)) = fun a => K.d n v (g.e n a) := by
  classical
  funext a
  unfold d
  refine Fintype.sum_equiv (g.e (n+1)) _ _ (fun b => ?_)
  simp only [g.order]

theorem Involution.d_admissible (g : K.Involution) (n : Nat) (v : K.Vec (n+1))
    (hv : ∀ b, g.e (n+1) b ≠ b → v b = 0) :
    ∀ a, g.e n a ≠ a → K.d n v a = 0 := by
  classical
  intro a ha
  unfold d
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : a.val ⊆ b.val
  · rw [ite_eq_left h, hv b (fun e => ha (g.adm h e))]
  · rw [ite_eq_right h]

noncomputable def Involution.boundary (g : K.Involution) : BasisInvolution.Boundary (g.basis K) where
  d n v := fun a => toBit (K.d n (fun b => ofBit (v b)) a)
  zero n := by
    funext a
    change toBit (K.d n (fun _ => 0) a) = false
    rw [show (fun _ : K.Face (n+1) => (0 : ZMod 2)) = 0 from rfl, K.d_zero]
    exact toBit_zero
  add n x y := by
    funext a
    change toBit (K.d n (fun b => ofBit (xor (x b) (y b))) a) =
      xor (toBit (K.d n (fun b => ofBit (x b)) a)) (toBit (K.d n (fun b => ofBit (y b)) a))
    simp_rw [ofBit_xor]
    change toBit (K.d n ((fun b => ofBit (x b)) + (fun b => ofBit (y b))) a) = _
    erw [K.d_add]
    rw [← zmod_roundtrip (xor _ _), ofBit_xor, bit_roundtrip, bit_roundtrip]
    rfl
  dd n x := by
    funext a
    change toBit (K.d n (fun b => ofBit (toBit (K.d (n+1) (fun c => ofBit (x c)) b))) a) = false
    simp_rw [bit_roundtrip]
    rw [K.dd]
    exact toBit_zero
  equivariant n x := by
    funext a
    change toBit (K.d n (fun b => ofBit (x (g.e (n+1) b))) a) =
      toBit (K.d n (fun b => ofBit (x b)) (g.e n a))
    exact congrArg (fun v : K.Vec n => toBit (v a))
      (g.d_equivariant K n (fun b => ofBit (x b)))
  admissible n := by
    intro x hx a ha
    change toBit (K.d n (fun b => ofBit (x b)) a) = false
    rw [g.d_admissible K n (fun b => ofBit (x b)) (fun b hb => by rw [hx b hb, ofBit_false]) a ha,
      toBit_zero]

def Cycle (x : K.Vec n) : Prop :=
  match n with
  | 0 => True
  | n+1 => K.d n x = 0

def Acyclic : Prop :=
  ∀ n (x : K.Vec n), K.Cycle x → ∃ y : K.Vec (n+1), K.d n y = x

private theorem Involution.cycle_iff (g : K.Involution) {n : Nat} (x : K.Vec n) :
    (g.boundary K).Cycle (fun a => toBit (x a)) ↔ K.Cycle x := by
  cases n with
  | zero => rfl
  | succ n =>
    change ((fun a => toBit (K.d n (fun b => ofBit (toBit (x b))) a)) =
      fun _ => false) ↔ K.d n x = 0
    simp_rw [bit_roundtrip]
    constructor
    · intro h
      funext a
      have hh := congrArg ofBit (congrFun h a)
      simpa only [bit_roundtrip, ofBit_false, Pi.zero_apply] using hh
    · intro h
      rw [h]
      funext a
      exact toBit_zero

omit [Finite V] in
private theorem bounded_face [Fintype V] (n : Nat) (h : Fintype.card V < n)
    (a : K.Face n) : False := by
  have hc := Finset.card_le_univ a.val
  rw [a.property.2] at hc
  omega

/-- Simplicial Smith acyclicity, in augmented coefficient form:
a cycle supported on the fixed simplices bounds there if the total
complex is acyclic. -/
theorem Involution.smith (g : K.Involution) (hK : K.Acyclic)
    {n : Nat} (x : K.Vec n) (hx : K.Cycle x)
    (hfixed : ∀ a, g.e n a ≠ a → x a = 0) :
    ∃ y : K.Vec (n+1), (∀ b, g.e (n+1) b ≠ b → y b = 0) ∧ K.d n y = x := by
  classical
  let := Fintype.ofFinite V
  let B := g.basis K
  let D := g.boundary K
  have hD : D.Acyclic := by
    intro k v hv
    have he : (fun a => toBit (ofBit (v a))) = v := funext fun a => zmod_roundtrip _
    have hv' : D.Cycle (fun a => toBit (ofBit (v a))) := by rwa [he]
    have hcycle : K.Cycle (fun a => ofBit (v a)) :=
      (g.cycle_iff K _).1 hv'
    obtain ⟨w, hw⟩ := hK k _ hcycle
    refine ⟨fun a => toBit (w a), ?_⟩
    change (fun a => toBit (K.d k (fun b => ofBit (toBit (w b))) a)) = v
    simp_rw [bit_roundtrip]
    rw [hw]
    exact he
  have hN : ∀ k, Fintype.card V + 1 ≤ k → B.PairFace k → False := by
    intro k hk a
    exact K.bounded_face k (by omega) a.val
  have hf : B.VanishesOffFixed (fun a => toBit (x a)) := by
    intro a ha
    change toBit (x a) = false
    rw [hfixed a ha, toBit_zero]
  obtain ⟨z, hz, he⟩ := D.fill_fixed _ hN hD _ hf ((g.cycle_iff K x).2 hx)
  refine ⟨fun a => ofBit (z a), ?_, ?_⟩
  · intro a ha
    change ofBit (z a) = 0
    rw [hz a ha, ofBit_false]
  · funext a
    have hh := congrArg ofBit (congrFun he a)
    change ofBit (toBit (K.d n (fun b => ofBit (z b)) a)) = ofBit (toBit (x a)) at hh
    simpa only [bit_roundtrip] using hh

#print axioms Involution.smith


/-- Fixedness can be tested in the canonical degree given by cardinality,
so it defines a genuine subcomplex rather than a graded predicate only. -/
def Involution.fixed (g : K.Involution) : Complex V where
  face s := ∃ hs : K.face s, g.e s.card ⟨s, hs, rfl⟩ = ⟨s, hs, rfl⟩
  empty := by
    refine ⟨K.empty, Subtype.ext ?_⟩
    exact Finset.card_eq_zero.mp ((g.e (∅ : Finset V).card ⟨∅, K.empty, rfl⟩).property.2)
  down := by
    intro s t ht hsub
    obtain ⟨ht, he⟩ := ht
    have hs := K.down ht hsub
    exact ⟨hs, g.adm (a := ⟨s, hs, rfl⟩) hsub he⟩

def Involution.forgetFixed (g : K.Involution) (a : (g.fixed K).Face n) : K.Face n :=
  ⟨a.val, a.property.1.choose, a.property.2⟩

omit [Finite V] in
theorem Involution.forgetFixed_fixed (g : K.Involution) {n : Nat}
    (a : (g.fixed K).Face n) : g.e n (g.forgetFixed K a) = g.forgetFixed K a := by
  obtain ⟨s,hs,hn⟩ := a
  subst n
  exact hs.choose_spec

def Involution.fromFixed (g : K.Involution) {n : Nat} (a : K.Face n)
    (ha : g.e n a = a) : (g.fixed K).Face n :=
  ⟨a.val, by
    obtain ⟨s,hs,hn⟩ := a
    subst n
    exact ⟨hs, ha⟩, a.property.2⟩

omit [Finite V] in
@[simp] theorem Involution.forget_fromFixed (g : K.Involution) {n : Nat}
    (a : K.Face n) (ha : g.e n a = a) :
    g.forgetFixed K (g.fromFixed K a ha) = a := rfl

omit [Finite V] in
@[simp] theorem Involution.from_forgetFixed (g : K.Involution) {n : Nat}
    (a : (g.fixed K).Face n) (ha : g.e n (g.forgetFixed K a) = g.forgetFixed K a) :
    g.fromFixed K (g.forgetFixed K a) ha = a := rfl

def Involution.fixedEquiv (g : K.Involution) (n : Nat) :
    {a : K.Face n // g.e n a = a} ≃ (g.fixed K).Face n where
  toFun a := g.fromFixed K a.val a.property
  invFun a := ⟨g.forgetFixed K a,g.forgetFixed_fixed K a⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def Involution.extend (g : K.Involution) {n : Nat}
    (x : (g.fixed K).Vec n) : K.Vec n := by
  classical
  exact fun a => if h : g.e n a = a then x (g.fromFixed K a h) else 0

omit [Finite V] in
theorem Involution.extend_support (g : K.Involution) {n : Nat} (x : (g.fixed K).Vec n)
    (a : K.Face n) (ha : g.e n a ≠ a) : g.extend K x a = 0 := by
  classical
  simp only [extend, dite_eq_right ha]

omit [Finite V] in
theorem Involution.extend_forget (g : K.Involution) {n : Nat} (x : (g.fixed K).Vec n)
    (a : (g.fixed K).Face n) : g.extend K x (g.forgetFixed K a) = x a := by
  classical
  simp only [extend, dite_eq_left (g.forgetFixed_fixed K a), from_forgetFixed]

omit [Finite V] in
theorem Involution.extend_zero (g : K.Involution) (n : Nat) :
    g.extend K (0 : (g.fixed K).Vec n) = 0 := by
  classical
  funext a
  unfold extend
  split <;> rfl

theorem Involution.extend_d (g : K.Involution) (n : Nat) (x : (g.fixed K).Vec (n+1)) :
    K.d n (g.extend K x) = g.extend K ((g.fixed K).d n x) := by
  classical
  funext a
  by_cases h : g.e n a = a
  · classical
    have e (b : K.Face (n+1)) :
        (if a.val ⊆ b.val then g.extend K x b else 0) =
        if g.e (n+1) b = b then (if a.val ⊆ b.val then g.extend K x b else 0) else 0 := by
      by_cases hb : g.e (n+1) b = b
      · simp only [ite_eq_left hb]
      · simp only [ite_eq_right hb, g.extend_support K x b hb, ite_self]
    unfold d
    change (∑ b : K.Face (n+1), if a.val ⊆ b.val then g.extend K x b else 0) =
      g.extend K ((g.fixed K).d n x) a
    conv_lhs => arg 2; ext b; rw [e]
    rw [← Finset.sum_filter]
    let : Fintype {b : K.Face (n+1) // g.e (n+1) b = b} :=
      ⟨Finset.univ.subtype _, fun b => by simp⟩
    rw [← Finset.sum_subtype_eq_sum_filter]
    rw [show g.extend K ((g.fixed K).d n x) a = (g.fixed K).d n x (g.fromFixed K a h) by
      simp only [extend, dite_eq_left h]]
    unfold d
    refine Fintype.sum_equiv (g.fixedEquiv K (n+1))
      (fun b => if a.val ⊆ b.val.val then g.extend K x b.val else (0 : ZMod 2))
      (fun b => if a.val ⊆ b.val then x b else (0 : ZMod 2)) ?_
    intro b
    change (if a.val ⊆ b.val.val then g.extend K x b.val else 0) =
      (if a.val ⊆ b.val.val then x (g.fromFixed K b.val b.property) else 0)
    rw [show g.extend K x b.val = x (g.fromFixed K b.val b.property) by
      simp only [extend, dite_eq_left b.property]]
  · rw [g.extend_support K _ a h]
    exact g.d_admissible K n _ (g.extend_support K x) a h

/-- Smith acyclicity of the actual fixed subcomplex of a finite
simplicial complex, for an admissible involution. -/
theorem Involution.smith_subcomplex (g : K.Involution) (hK : K.Acyclic) :
    (g.fixed K).Acyclic := by
  intro n x hx
  have hc : K.Cycle (g.extend K x) := by
    cases n with
    | zero => trivial
    | succ n =>
      change (g.fixed K).d n x = 0 at hx
      change K.d n (g.extend K x) = 0
      rw [g.extend_d K, hx, g.extend_zero K]
  obtain ⟨y, hy, hy'⟩ := g.smith K hK _ hc (g.extend_support K x)
  let z : (g.fixed K).Vec (n+1) := fun a => y (g.forgetFixed K a)
  have hz : g.extend K z = y := by
    funext a
    classical
    by_cases ha : g.e (n+1) a = a
    · simp only [extend, dite_eq_left ha, z, forget_fromFixed]
    · rw [g.extend_support K z a ha, hy a ha]
  refine ⟨z, ?_⟩
  funext a
  have he := congrFun hy' (g.forgetFixed K a)
  rw [← hz, g.extend_d K, g.extend_forget K, g.extend_forget K] at he
  exact he

#print axioms Involution.smith_subcomplex


def Involution.Commutes (g h : K.Involution) : Prop :=
  ∀ n a, g.e n (h.e n a) = h.e n (g.e n a)

omit [Finite V] in
private theorem Involution.maps_fixed (g h : K.Involution) (hg : g.Commutes K h)
    {n : Nat} (a : K.Face n) (ha : g.e n a = a) :
    g.e n (h.e n a) = h.e n a := by rw [hg, ha]

def Involution.restrict (g h : K.Involution) (hg : g.Commutes K h) :
    (g.fixed K).Involution := by
  let act (n : Nat) (a : (g.fixed K).Face n) : (g.fixed K).Face n :=
    g.fromFixed K (h.e n (g.forgetFixed K a))
      (g.maps_fixed K h hg _ (g.forgetFixed_fixed K a))
  have hin (n : Nat) (a : (g.fixed K).Face n) : act n (act n a) = a := by
    apply Subtype.ext
    change (h.e n (h.e n (g.forgetFixed K a))).val = a.val
    rw [h.invol]
    rfl
  refine ⟨fun n => ⟨act n, act n, hin n, hin n⟩, hin, ?_, ?_⟩
  · intro n m a b
    exact h.order (g.forgetFixed K a) (g.forgetFixed K b)
  · intro n m a b hab hb
    have hfb : h.e m (g.forgetFixed K b) = g.forgetFixed K b := by
      apply Subtype.ext
      exact congrArg (fun x : (g.fixed K).Face m => x.val) hb
    have hfa := h.adm (a := g.forgetFixed K a) (b := g.forgetFixed K b) hab hfb
    apply Subtype.ext
    exact congrArg (fun x : K.Face n => x.val) hfa

omit [Finite V] in
theorem Involution.restrict_forget (g h : K.Involution) (hg : g.Commutes K h)
    {n : Nat} (a : (g.fixed K).Face n) :
    g.forgetFixed K ((g.restrict K h hg).e n a) = h.e n (g.forgetFixed K a) := rfl

omit [Finite V] in
theorem Involution.restrict_commute (g h j : K.Involution)
    (hgh : g.Commutes K h) (hgj : g.Commutes K j) (hhj : h.Commutes K j) :
    (g.restrict K h hgh).Commutes (g.fixed K) (g.restrict K j hgj) := by
  intro n a
  apply Subtype.ext
  show (h.e n (j.e n (g.forgetFixed K a))).val = (j.e n (h.e n (g.forgetFixed K a))).val
  rw [hhj]

/-- Iterated Smith for pairwise commuting admissible involutions.
A common fixed cycle has a common fixed filling in an acyclic complex.
There is no assumption about the size of the action group. -/
theorem smith_family (m : Nat) :
    ∀ (K : Complex V) (f : Fin m → K.Involution),
      (∀ i j, (f i).Commutes K (f j)) →
      K.Acyclic → ∀ n (x : K.Vec n), K.Cycle x →
      (∀ i a, (f i).e n a ≠ a → x a = 0) →
      ∃ y : K.Vec (n+1), (∀ i b, (f i).e (n+1) b ≠ b → y b = 0) ∧ K.d n y = x := by
  classical
  induction m with
  | zero =>
    intro K f _ hK n x hx _
    obtain ⟨y,hy⟩ := hK n x hx
    exact ⟨y, fun i => Fin.elim0 i, hy⟩
  | succ m ih =>
    intro K f hc hK n x hx hs
    let g := f 0
    let F := g.fixed K
    let fs : Fin m → F.Involution := fun i => g.restrict K (f i.succ) (hc 0 i.succ)
    let z : F.Vec n := fun a => x (g.forgetFixed K a)
    have hxe : g.extend K z = x := by
      funext a
      by_cases ha : g.e n a = a
      · simp only [Involution.extend, dite_eq_left ha, z, Involution.forget_fromFixed]
      · rw [g.extend_support K z a ha]
        exact (hs 0 a ha).symm
    have hz : F.Cycle z := by
      cases n with
      | zero => trivial
      | succ n =>
        change F.d n z = 0
        funext a
        have ee := congrFun hx (g.forgetFixed K a)
        change K.d n x (g.forgetFixed K a) = 0 at ee
        rw [← hxe, g.extend_d K, g.extend_forget K] at ee
        exact ee
    have hzs (i : Fin m) (a : F.Face n) (ha : (fs i).e n a ≠ a) : z a = 0 := by
      apply hs i.succ
      intro e
      apply ha
      apply Subtype.ext
      exact congrArg (fun x : K.Face n => x.val) e
    have hfc : ∀ i j : Fin m, (fs i).Commutes F (fs j) :=
      fun i j => g.restrict_commute K _ _ (hc 0 i.succ) (hc 0 j.succ) (hc i.succ j.succ)
    obtain ⟨w, hw, he⟩ := ih F fs hfc (g.smith_subcomplex K hK) n z hz hzs
    refine ⟨g.extend K w, ?_, ?_⟩
    · intro j b hb
      refine Fin.cases ?_ (fun k => ?_) j hb
      · exact g.extend_support K w b
      · intro hn
        by_cases hgb : g.e (n+1) b = b
        · have ht : (fs k).e (n+1) (g.fromFixed K b hgb) ≠ g.fromFixed K b hgb := by
            intro h
            apply hn
            apply Subtype.ext
            exact congrArg (fun x : F.Face (n+1) => x.val) h
          simp only [Involution.extend, dite_eq_left hgb, hw k _ ht]
        · exact g.extend_support K w b hgb
    · rw [g.extend_d K, he, hxe]

#print axioms smith_family


private theorem mul_sum_bit {I : Type} (s : Finset I) (f : I → ZMod 2) (c : ZMod 2) :
    c * (∑ i ∈ s, f i) = ∑ i ∈ s, c * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert, hi, mul_add, ih]

/-- A two-color obstruction in reduced degree zero of the common
fixed complex implies nonacyclicity of the finite total complex.
Only the fixed edges are tested for monochromaticity. -/
theorem nonacyclic_of_fixed_split (m : Nat)
    (f : Fin m → K.Involution) (hc : ∀ i j, (f i).Commutes K (f j))
    (color : K.Face 1 → Bool)
    (a₀ a₁ : K.Face 1) (ha₀ : color a₀ = false) (ha₁ : color a₁ = true)
    (hf₀ : ∀ i, (f i).e 1 a₀ = a₀) (hf₁ : ∀ i, (f i).e 1 a₁ = a₁)
    (hedge : ∀ b : K.Face 2, (∀ i, (f i).e 2 b = b) →
      ∀ a a' : K.Face 1, a.val ⊆ b.val → a'.val ⊆ b.val → color a = color a') :
    ¬ K.Acyclic := by
  classical
  intro hA
  let x : K.Vec 1 := fun a =>
    (if a = a₀ then 1 else 0) + (if a = a₁ then 1 else 0)
  have hx : K.Cycle x := by
    funext a
    change K.d 0 x a = 0
    have h : a.val = ∅ := Finset.card_eq_zero.mp a.property.2
    unfold d x
    simp only [h, Finset.empty_subset, ite_true, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ]
    decide
  have hs (i : Fin m) (a : K.Face 1) (h : (f i).e 1 a ≠ a) : x a = 0 := by
    have h₀ : a ≠ a₀ := fun he => h (he.symm ▸ hf₀ i)
    have h₁ : a ≠ a₁ := fun he => h (he.symm ▸ hf₁ i)
    simp [x, h₀, h₁]
  obtain ⟨z, hz, hzx⟩ := smith_family m K f hc hA 1 x hx hs
  let mark : K.Vec 1 → ZMod 2 := fun y => ∑ a : K.Face 1, ofBit (color a) * y a
  have hmark : mark x = 1 := by
    unfold mark x
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ha₀, ha₁]
    decide
  have hbound : mark (K.d 1 z) = 0 := by
    let empty : K.Face 0 := ⟨∅, K.empty, rfl⟩
    unfold mark d
    simp only [mul_sum_bit]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : ∀ i, (f i).e 2 b = b
    · obtain ⟨l,r,hlr,hhh⟩ := K.middle_two empty b (Finset.empty_subset _)
      have hh (a : K.Face 1) : a.val ⊆ b.val ↔ a = l ∨ a = r := by
        simpa only [show empty.val = ∅ from rfl, Finset.empty_subset, true_and] using hhh a
      have he := hedge b hb l r ((hh l).2 (Or.inl rfl)) ((hh r).2 (Or.inr rfl))
      simp_rw [mul_ite, mul_zero, hh]
      rw [← Finset.sum_filter]
      have heq : (Finset.univ.filter (fun a : K.Face 1 => a = l ∨ a = r)) = {l,r} := by
        ext a
        simp
      rw [heq, Finset.sum_insert (by simpa using hlr), Finset.sum_singleton, he,
        ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
    · obtain ⟨i,hi⟩ := not_forall.mp hb
      simp [hz i b hi]
  rw [hzx, hmark] at hbound
  exact (by decide : (1 : ZMod 2) ≠ 0) hbound

#print axioms nonacyclic_of_fixed_split

end Complex
end Zaremsky.Simplicial
