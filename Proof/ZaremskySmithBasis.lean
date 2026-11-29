import ZaremskySmithInvolution

/-!
Transport an actual involution on a graded simplex basis to the split
form used by Smith. The key is any injective numbering of simplices
in each degree. No choice of an orientation of orbits is postulated.
-/
namespace Zaremsky.Smith

structure BasisInvolution where
  Face : Nat → Type
  g : (n : Nat) → Face n → Face n
  invol : ∀ n a, g n (g n a) = a
  key : (n : Nat) → Face n → Nat
  key_inj : ∀ n {a b}, key n a = key n b → a = b

namespace BasisInvolution

variable (G : BasisInvolution)

def FixedFace (n : Nat) := {a : G.Face n // G.g n a = a}
def PairFace (n : Nat) := {a : G.Face n // G.key n a < G.key n (G.g n a)}
def split : SplitBasis := ⟨G.FixedFace, G.PairFace⟩

abbrev Vec (n : Nat) := G.Face n → Bool
def zero (n : Nat) : G.Vec n := fun _ => false
def add {n : Nat} (u v : G.Vec n) : G.Vec n := fun a => xor (u a) (v a)
def act {n : Nat} (u : G.Vec n) : G.Vec n := fun a => u (G.g n a)

def encode {n : Nat} (u : G.Vec n) : G.split.Coeff n :=
  (fun a => u a.val, fun a => u a.val, fun a => u (G.g n a.val))

private theorem pair_not_fixed (n : Nat) (a : G.PairFace n) : G.g n a.val ≠ a.val := by
  intro h
  have hlt := a.property
  rw [h] at hlt
  exact (Nat.lt_irrefl _) hlt

private theorem other_pair (n : Nat) {a : G.Face n} (h : G.g n a ≠ a)
    (h' : ¬ G.key n a < G.key n (G.g n a)) : G.key n (G.g n a) < G.key n (G.g n (G.g n a)) := by
  rw [G.invol]
  have hne : G.key n (G.g n a) ≠ G.key n a := fun e => h (G.key_inj n e)
  omega

noncomputable def decode {n : Nat} (x : G.split.Coeff n) : G.Vec n := by
  classical
  intro a
  exact if h : G.g n a = a then x.1 ⟨a,h⟩
    else if hl : G.key n a < G.key n (G.g n a) then x.2.1 ⟨a,hl⟩
    else x.2.2 ⟨G.g n a, G.other_pair n h hl⟩

@[simp] theorem decode_encode {n : Nat} (u : G.Vec n) : G.decode (G.encode u) = u := by
  funext a
  unfold decode
  split
  · rfl
  · split
    · rfl
    · exact congrArg u (G.invol n a)

@[simp] theorem encode_decode {n : Nat} (x : G.split.Coeff n) : G.encode (G.decode x) = x := by
  apply Prod.ext
  · funext a
    change (G.decode x) a.val = x.1 a
    simp [decode, a.property]
    rfl
  · apply Prod.ext
    · funext a
      change (G.decode x) a.val = x.2.1 a
      simp [decode, G.pair_not_fixed n a, a.property]
      rfl
    · funext a
      change (G.decode x) (G.g n a.val) = x.2.2 a
      have hn : G.g n (G.g n a.val) ≠ G.g n a.val := by
        rw [G.invol]
        exact Ne.symm (G.pair_not_fixed n a)
      have hl : ¬ G.key n (G.g n a.val) < G.key n (G.g n (G.g n a.val)) := by
        rw [G.invol]
        exact Nat.not_lt_of_ge (Nat.le_of_lt a.property)
      unfold decode
      rw [dite_eq_right hn, dite_eq_right hl]
      apply congrArg x.2.2
      apply Subtype.ext
      exact G.invol n a.val

@[simp] theorem encode_zero (n : Nat) : G.encode (G.zero n) = G.split.zero n := rfl

@[simp] theorem encode_add {n : Nat} (u v : G.Vec n) :
    G.encode (G.add u v) = SplitBasis.add (G.encode u) (G.encode v) := rfl

@[simp] theorem encode_act {n : Nat} (u : G.Vec n) :
    G.encode (G.act u) = SplitBasis.act (G.encode u) := by
  apply Prod.ext
  · funext a
    exact congrArg u a.property
  · apply Prod.ext
    · rfl
    · funext a
      exact congrArg u (G.invol n a.val)

@[simp] theorem decode_zero (n : Nat) : G.decode (G.split.zero n) = G.zero n := by
  rw [← G.encode_zero, G.decode_encode]

@[simp] theorem decode_add {n : Nat} (x y : G.split.Coeff n) :
    G.decode (SplitBasis.add x y) = G.add (G.decode x) (G.decode y) := by
  rw [← G.decode_encode (G.add (G.decode x) (G.decode y)), G.encode_add,
    G.encode_decode, G.encode_decode]

@[simp] theorem decode_act {n : Nat} (x : G.split.Coeff n) :
    G.decode (SplitBasis.act x) = G.act (G.decode x) := by
  rw [← G.decode_encode (G.act (G.decode x)), G.encode_act, G.encode_decode]

def VanishesOffFixed {n : Nat} (v : G.Vec n) : Prop :=
  ∀ a, G.g n a ≠ a → v a = false

theorem encode_fixed (n : Nat) (v : G.Vec n) :
    SplitBasis.Fixed (G.encode v) ↔ G.VanishesOffFixed v := by
  constructor
  · intro h a hn
    by_cases hl : G.key n a < G.key n (G.g n a)
    · exact congrFun h.1 (⟨a,hl⟩ : G.PairFace n)
    · have he := congrFun h.2 (⟨G.g n a, G.other_pair n hn hl⟩ : G.PairFace n)
      change v (G.g n (G.g n a)) = false at he
      rwa [G.invol] at he
  · intro h
    constructor
    · funext a
      exact h a.val (G.pair_not_fixed n a)
    · funext a
      apply h
      rw [G.invol]
      exact Ne.symm (G.pair_not_fixed n a)

/-- A usable interface for an actual boundary written in terms of
simplices, not their two-element orbits. Admissibility says that a
boundary of fixed simplices uses only fixed simplices. -/
structure Boundary (G : BasisInvolution) where
  d : (n : Nat) → G.Vec (n+1) → G.Vec n
  zero : ∀ n, d n (G.zero (n+1)) = G.zero n
  add : ∀ n x y, d n (G.add x y) = G.add (d n x) (d n y)
  dd : ∀ n x, d n (d (n+1) x) = G.zero n
  equivariant : ∀ n x, d n (G.act x) = G.act (d n x)
  admissible : ∀ n {x}, G.VanishesOffFixed x → G.VanishesOffFixed (d n x)

noncomputable def Boundary.toPermutation {G : BasisInvolution} (D : Boundary G) :
    PermutationComplex G.split where
  d n x := G.encode (D.d n (G.decode x))
  d_zero n := by rw [G.decode_zero, D.zero, G.encode_zero]
  d_add n x y := by rw [G.decode_add, D.add, G.encode_add]
  dd n x := by rw [G.decode_encode, D.dd, G.encode_zero]
  equivariant n x := by rw [G.decode_act, D.equivariant, G.encode_act]
  admissible n := by
    intro x hx
    apply (G.encode_fixed _ _).2
    apply D.admissible
    apply (G.encode_fixed _ _).1
    rwa [G.encode_decode]

def Boundary.Cycle {G : BasisInvolution} (D : Boundary G) :
    {n : Nat} → G.Vec n → Prop
  | 0, _ => True
  | n+1, x => D.d n x = G.zero n

def Boundary.Acyclic {G : BasisInvolution} (D : Boundary G) : Prop :=
  ∀ n (x : G.Vec n), D.Cycle x → ∃ y : G.Vec (n+1), D.d n y = x

private theorem Boundary.cycle_equiv {G : BasisInvolution} (D : Boundary G)
    {n : Nat} (x : G.split.Coeff n) :
    D.toPermutation.chains.Cycle x ↔ D.Cycle (G.decode x) := by
  cases n with
  | zero => rfl
  | succ n =>
    change G.encode (D.d n (G.decode x)) = G.split.zero n ↔
      D.d n (G.decode x) = G.zero n
    rw [← G.encode_zero]
    constructor
    · intro h
      have hh := congrArg G.decode h
      simpa only [G.decode_encode] using hh
    · intro h
      rw [h]

private theorem Boundary.fixed_cycle_equiv {G : BasisInvolution} (D : Boundary G)
    {n : Nat} (x : D.toPermutation.fixed.chains.C n) :
    D.toPermutation.fixed.chains.Cycle x ↔ D.Cycle (G.decode x.val) := by
  cases n with
  | zero => rfl
  | succ n =>
    change ((⟨_, _⟩ : {c : G.split.Coeff n // SplitBasis.Fixed c}) =
        ⟨G.split.zero n, _⟩) ↔ _
    erw [Subtype.mk.injEq]
    exact D.cycle_equiv x.val

/-- A mod-two cycle supported on fixed simplices bounds a chain
supported on fixed simplices whenever the total complex is acyclic. -/
theorem Boundary.fill_fixed {G : BasisInvolution} (D : Boundary G)
    (N : Nat) (hN : ∀ n, N ≤ n → G.PairFace n → False)
    (hD : D.Acyclic) {n : Nat} (x : G.Vec n)
    (hfixed : G.VanishesOffFixed x) (hx : D.Cycle x) :
    ∃ y : G.Vec (n+1), G.VanishesOffFixed y ∧ D.d n y = x := by
  have htotal (k : Nat) : D.toPermutation.chains.ExactAt k := by
    intro v hv
    obtain ⟨w, hw⟩ := hD k (G.decode v) ((D.cycle_equiv v).1 hv)
    refine ⟨G.encode w, ?_⟩
    change G.encode (D.d k (G.decode (G.encode w))) = v
    rw [G.decode_encode, hw]; exact G.encode_decode _
  have hfill := D.toPermutation.fixedAcyclic N hN htotal n
  let v : D.toPermutation.fixed.chains.C n := ⟨G.encode x, (G.encode_fixed _ _).2 hfixed⟩
  have hv : D.Cycle (G.decode v.val) := by
    change D.Cycle (G.decode (G.encode x))
    rwa [G.decode_encode]
  obtain ⟨w, hw⟩ := hfill v ((D.fixed_cycle_equiv v).2 hv)
  refine ⟨G.decode w.val, ?_, ?_⟩
  · apply (G.encode_fixed _ _).1
    erw [G.encode_decode]
    exact w.property
  · have he := congrArg (fun t : D.toPermutation.fixed.chains.C n => G.decode t.val) hw
    change G.decode (G.encode (D.d n (G.decode w.val))) =
      G.decode (G.encode x) at he
    simpa only [G.decode_encode] using he

#print axioms Boundary.fill_fixed

#print axioms Boundary.toPermutation

end BasisInvolution
end Zaremsky.Smith
