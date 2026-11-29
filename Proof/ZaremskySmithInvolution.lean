import ZaremskySmithDescent

/-!
A checked Smith short exact sequence for a graded permutation basis over
F₂. A pair index denotes a free two-element orbit of the involution.
No group- or simplicial-homology axiom is used in the descent.
-/
namespace Zaremsky.Smith

namespace Chains

structure Closed (K : Chains) where
  P : {n : Nat} → K.C n → Prop
  zero : ∀ n, P (K.zero n)
  add : ∀ {n} {x y : K.C n}, P x → P y → P (K.add x y)
  d : ∀ n {x : K.C (n+1)}, P x → P (K.d n x)

def Closed.chains {K : Chains} (S : K.Closed) : Chains where
  C n := {x : K.C n // S.P x}
  zero n := ⟨K.zero n, S.zero n⟩
  add x y := ⟨K.add x.val y.val, S.add x.property y.property⟩
  add_zero x := Subtype.ext (K.add_zero x.val)
  add_self x := Subtype.ext (K.add_self x.val)
  d n x := ⟨K.d n x.val, S.d n x.property⟩
  d_add n x y := Subtype.ext (K.d_add n x.val y.val)
  dd n x := Subtype.ext (K.dd n x.val)

def Closed.inclusion {K : Chains} (S T : K.Closed)
    (h : ∀ {n} {x : K.C n}, S.P x → T.P x) : Map S.chains T.chains where
  f x := ⟨x.val, h x.property⟩
  zero _ := rfl
  add _ _ := rfl
  chain _ _ := rfl

def Closed.forget {K : Chains} (S : K.Closed) : Map S.chains K where
  f x := x.val
  zero _ := rfl
  add _ _ := rfl
  chain _ _ := rfl

end Chains

structure SplitBasis where
  F : Nat → Type
  P : Nat → Type

namespace SplitBasis

def Coeff (B : SplitBasis) (n : Nat) :=
  (B.F n → Bool) × (B.P n → Bool) × (B.P n → Bool)

def zero (B : SplitBasis) (n : Nat) : B.Coeff n := (fun _ => false, fun _ => false, fun _ => false)

def add {B : SplitBasis} {n : Nat} (x y : B.Coeff n) : B.Coeff n :=
  (fun a => xor (x.1 a) (y.1 a), fun a => xor (x.2.1 a) (y.2.1 a),
    fun a => xor (x.2.2 a) (y.2.2 a))

def act {B : SplitBasis} {n : Nat} (x : B.Coeff n) : B.Coeff n := (x.1,x.2.2,x.2.1)
def fixedPart {B : SplitBasis} {n : Nat} (x : B.Coeff n) : B.Coeff n :=
  (x.1, fun _ => false, fun _ => false)
def pairPart {B : SplitBasis} {n : Nat} (x : B.Coeff n) : B.Coeff n :=
  (fun _ => false, x.2.1, x.2.2)
def norm {B : SplitBasis} {n : Nat} (x : B.Coeff n) : B.Coeff n := add x (act x)
def half {B : SplitBasis} {n : Nat} (x : B.Coeff n) : B.Coeff n :=
  (fun _ => false, x.2.1, fun _ => false)

abbrev Inv {B : SplitBasis} {n : Nat} (x : B.Coeff n) := x.2.1 = x.2.2
abbrev Fixed {B : SplitBasis} {n : Nat} (x : B.Coeff n) :=
  x.2.1 = (fun _ => false) ∧ x.2.2 = (fun _ => false)
abbrev Norm {B : SplitBasis} {n : Nat} (x : B.Coeff n) :=
  x.1 = (fun _ => false) ∧ Inv x

private theorem coeff_ext {B : SplitBasis} {n : Nat} {x y : B.Coeff n}
    (h₁ : x.1 = y.1) (h₂ : x.2.1 = y.2.1) (h₃ : x.2.2 = y.2.2) : x = y :=
  Prod.ext h₁ (Prod.ext h₂ h₃)

private theorem xor_lzero (a : Bool) : xor false a = a := by cases a <;> rfl
private theorem xor_rzero (a : Bool) : xor a false = a := by cases a <;> rfl
private theorem xor_self (a : Bool) : xor a a = false := by cases a <;> rfl
private theorem xor_comm (a b : Bool) : xor a b = xor b a := by cases a <;> cases b <;> rfl
private theorem xor_four (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem add_zero {B : SplitBasis} {n : Nat} (x : B.Coeff n) : add x (B.zero n) = x :=
  coeff_ext (funext fun _ => xor_rzero _) (funext fun _ => xor_rzero _) (funext fun _ => xor_rzero _)

theorem add_self {B : SplitBasis} {n : Nat} (x : B.Coeff n) : add x x = B.zero n :=
  coeff_ext (funext fun _ => xor_self _) (funext fun _ => xor_self _) (funext fun _ => xor_self _)

theorem norm_norm {B : SplitBasis} {n : Nat} (x : B.Coeff n) : Norm (norm x) :=
  ⟨funext fun _ => xor_self _, funext fun _ => xor_comm _ _⟩

theorem norm_add {B : SplitBasis} {n : Nat} (x y : B.Coeff n) :
    norm (add x y) = add (norm x) (norm y) :=
  coeff_ext (funext fun _ => xor_four _ _ _ _) (funext fun _ => xor_four _ _ _ _)
    (funext fun _ => xor_four _ _ _ _)

theorem norm_eq_zero {B : SplitBasis} {n : Nat} {x : B.Coeff n} (h : Inv x) :
    norm x = B.zero n := by
  change add x (act x) = _
  have hact : act x = x := coeff_ext rfl h.symm h
  rw [hact, add_self]

theorem inv_of_norm_eq_zero {B : SplitBasis} {n : Nat} {x : B.Coeff n}
    (h : norm x = B.zero n) : Inv x := by
  funext k
  have hk := congrArg (fun y : B.Coeff n => y.2.1 k) h
  change xor (x.2.1 k) (x.2.2 k) = false at hk
  cases hx : x.2.1 k <;> cases hy : x.2.2 k <;> simp_all

theorem norm_half {B : SplitBasis} {n : Nat} {x : B.Coeff n} (h : Norm x) :
    norm (half x) = x :=
  coeff_ext h.1.symm (funext fun _ => xor_rzero _)
    ((funext fun _ => xor_lzero _).trans h.2)

theorem split_add {B : SplitBasis} {n : Nat} (x : B.Coeff n) :
    add (fixedPart x) (pairPart x) = x :=
  coeff_ext (funext fun _ => xor_rzero _) (funext fun _ => xor_lzero _) (funext fun _ => xor_lzero _)

theorem fixed_add {B : SplitBasis} {n : Nat} (x y : B.Coeff n) :
    fixedPart (add x y) = add (fixedPart x) (fixedPart y) := rfl
theorem pair_add {B : SplitBasis} {n : Nat} (x y : B.Coeff n) :
    pairPart (add x y) = add (pairPart x) (pairPart y) := rfl

theorem fixed_id {B : SplitBasis} {n : Nat} {x : B.Coeff n} (h : Fixed x) :
    fixedPart x = x := coeff_ext rfl h.1.symm h.2.symm
theorem pair_id {B : SplitBasis} {n : Nat} {x : B.Coeff n} (h : Norm x) :
    pairPart x = x := coeff_ext h.1.symm rfl rfl
theorem fixed_of_norm {B : SplitBasis} {n : Nat} {x : B.Coeff n} (h : Norm x) :
    fixedPart x = B.zero n := coeff_ext h.1 rfl rfl
theorem pair_of_fixed {B : SplitBasis} {n : Nat} {x : B.Coeff n} (h : Fixed x) :
    pairPart x = B.zero n := coeff_ext rfl h.1 h.2

end SplitBasis

open SplitBasis

structure PermutationComplex (B : SplitBasis) where
  d : (n : Nat) → B.Coeff (n+1) → B.Coeff n
  d_zero : ∀ n, d n (B.zero (n+1)) = B.zero n
  d_add : ∀ n x y, d n (SplitBasis.add x y) = SplitBasis.add (d n x) (d n y)
  dd : ∀ n x, d n (d (n+1) x) = B.zero n
  equivariant : ∀ n x, d n (act x) = act (d n x)
  admissible : ∀ n {x}, Fixed x → Fixed (d n x)

namespace PermutationComplex

variable {B : SplitBasis} (K : PermutationComplex B)

def chains : Chains where
  C := B.Coeff
  zero := B.zero
  add := SplitBasis.add
  add_zero := SplitBasis.add_zero
  add_self := SplitBasis.add_self
  d := K.d
  d_add := K.d_add
  dd := K.dd

theorem d_norm (n : Nat) (x : B.Coeff (n+1)) :
    K.d n (norm x) = norm (K.d n x) := by
  unfold norm
  rw [K.d_add, K.equivariant]

theorem inv_d (n : Nat) {x : B.Coeff (n+1)} (hx : Inv x) : Inv (K.d n x) := by
  apply inv_of_norm_eq_zero
  rw [← K.d_norm, norm_eq_zero hx, K.d_zero]

theorem norm_d (n : Nat) {x : B.Coeff (n+1)} (hx : Norm x) : Norm (K.d n x) := by
  rw [← norm_half hx, K.d_norm]
  exact norm_norm _

def invariant : K.chains.Closed where
  P := Inv
  zero _ := rfl
  add := by
    intro n x y hx hy
    change (fun a => xor (x.2.1 a) (y.2.1 a)) = (fun a => xor (x.2.2 a) (y.2.2 a))
    rw [hx, hy]
  d := K.inv_d

def fixed : K.chains.Closed where
  P := Fixed
  zero _ := ⟨rfl, rfl⟩
  add := by
    intro n x y hx hy
    constructor
    · change (fun a => xor (x.2.1 a) (y.2.1 a)) = _
      rw [hx.1, hy.1]; rfl
    · change (fun a => xor (x.2.2 a) (y.2.2 a)) = _
      rw [hx.2, hy.2]; rfl
  d := K.admissible

def normImage : K.chains.Closed where
  P := Norm
  zero _ := ⟨rfl, rfl⟩
  add := by
    intro n x y hx hy
    constructor
    · change (fun a => xor (x.1 a) (y.1 a)) = _
      rw [hx.1, hy.1]; rfl
    · exact K.invariant.add hx.2 hy.2
  d := K.norm_d

def toNorm : Map K.chains K.normImage.chains where
  f x := ⟨norm x, norm_norm x⟩
  zero _ := rfl
  add x y := Subtype.ext (norm_add x y)
  chain n x := Subtype.ext (K.d_norm n x).symm

def shortExact : ShortExact K.invariant.chains K.chains K.normImage.chains where
  incl := K.invariant.forget
  proj := K.toNorm
  injective h := Subtype.ext h
  onto y := ⟨half y.val, Subtype.ext (norm_half y.property)⟩
  zero x := Subtype.ext (norm_eq_zero x.property)
  kernel x hx := ⟨⟨x, inv_of_norm_eq_zero (congrArg Subtype.val hx)⟩, rfl⟩

private theorem d_parts (n : Nat) (x : B.Coeff (n+1)) (hx : Inv x) :
    fixedPart (K.d n x) = K.d n (fixedPart x) ∧
    pairPart (K.d n x) = K.d n (pairPart x) := by
  have hf : Fixed (K.d n (fixedPart x)) := K.admissible n ⟨rfl, rfl⟩
  have hn : Norm (K.d n (pairPart x)) := K.norm_d n ⟨rfl, hx⟩
  have h := K.d_add n (fixedPart x) (pairPart x)
  rw [split_add] at h
  constructor
  · rw [h, fixed_add, fixed_id hf, fixed_of_norm hn, SplitBasis.add_zero]
  · rw [h, pair_add, pair_of_fixed hf, pair_id hn]
    exact coeff_ext (funext fun _ => xor_lzero _) (funext fun _ => xor_lzero _)
      (funext fun _ => xor_lzero _)

def normRetract : Retract K.normImage.chains K.invariant.chains where
  sec := K.normImage.inclusion K.invariant (fun h => h.2)
  ret :=
    { f := fun x => ⟨pairPart x.val, ⟨rfl, x.property⟩⟩
      zero := fun _ => rfl
      add := fun x y => Subtype.ext (pair_add x.val y.val)
      chain := fun n x => Subtype.ext (K.d_parts n x.val x.property).2 }
  split x := Subtype.ext (pair_id x.property)

def fixedRetract : Retract K.fixed.chains K.invariant.chains where
  sec := K.fixed.inclusion K.invariant (fun h => h.1.trans h.2.symm)
  ret :=
    { f := fun x => ⟨fixedPart x.val, ⟨rfl, rfl⟩⟩
      zero := fun _ => rfl
      add := fun x y => Subtype.ext (fixed_add x.val y.val)
      chain := fun n x => Subtype.ext (K.d_parts n x.val x.property).1 }
  split x := Subtype.ext (fixed_id x.property)

theorem norm_bounded (n : Nat) (h : (B.P n → False)) : K.normImage.chains.ExactAt n := by
  intro x _
  have hx : x.val = B.zero n := coeff_ext x.property.1
    (funext fun a => False.elim (h a)) (funext fun a => False.elim (h a))
  refine ⟨K.normImage.chains.zero (n+1), Subtype.ext ?_⟩
  change K.d n (B.zero (n+1)) = x.val
  rw [K.d_zero, hx]

/-- Smith acyclicity for chains with a bounded permutation basis and
an admissible involution. Both augmentation and all ordinary degrees
are included. -/
theorem fixedAcyclic (N : Nat) (hN : ∀ n, N ≤ n → (B.P n → False))
    (hK : ∀ n, K.chains.ExactAt n) : ∀ n, K.fixed.chains.ExactAt n :=
  fixed_exact K.shortExact K.normRetract K.fixedRetract N
    (fun n h => K.norm_bounded n (hN n h)) hK

#print axioms fixedAcyclic

end PermutationComplex
end Zaremsky.Smith
