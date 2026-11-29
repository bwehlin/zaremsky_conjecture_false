import Std

/-!
The algebraic descent in simplicial Smith theory over F₂.
Degree 0 is the augmentation target; vertices are in degree 1.
Construction of the exact sequence from simplicial chains is separate.
-/
namespace Zaremsky.Smith

structure Chains where
  C : Nat → Type
  zero : (n : Nat) → C n
  add : {n : Nat} → C n → C n → C n
  add_zero : {n : Nat} → (x : C n) → add x (zero n) = x
  add_self : {n : Nat} → (x : C n) → add x x = zero n
  d : (n : Nat) → C (n+1) → C n
  d_add : (n : Nat) → (x y : C (n+1)) →
    d n (add x y) = add (d n x) (d n y)
  dd : (n : Nat) → (x : C (n+2)) → d n (d (n+1) x) = zero n

namespace Chains

def Cycle (K : Chains) : {n : Nat} → K.C n → Prop
  | 0, _ => True
  | n+1, x => K.d n x = K.zero n

def ExactAt (K : Chains) (n : Nat) : Prop :=
  ∀ x : K.C n, K.Cycle x → ∃ y : K.C (n+1), K.d n y = x

end Chains

structure Map (A B : Chains) where
  f : {n : Nat} → A.C n → B.C n
  zero : (n : Nat) → f (A.zero n) = B.zero n
  add : {n : Nat} → (x y : A.C n) → f (A.add x y) = B.add (f x) (f y)
  chain : (n : Nat) → (x : A.C (n+1)) → f (A.d n x) = B.d n (f x)

theorem Map.cycle {A B : Chains} (f : Map A B) {n : Nat}
    {x : A.C n} (hx : A.Cycle x) : B.Cycle (f.f x) := by
  cases n with
  | zero => trivial
  | succ n =>
    change A.d n x = A.zero n at hx
    change B.d n (f.f x) = B.zero n
    rw [← f.chain, hx, f.zero]

structure ShortExact (A C D : Chains) where
  incl : Map A C
  proj : Map C D
  injective : {n : Nat} → {x y : A.C n} → incl.f x = incl.f y → x = y
  onto : {n : Nat} → (y : D.C n) → ∃ x : C.C n, proj.f x = y
  zero : {n : Nat} → (x : A.C n) → proj.f (incl.f x) = D.zero n
  kernel : {n : Nat} → (x : C.C n) → proj.f x = D.zero n →
    ∃ a : A.C n, incl.f a = x

theorem kernel_exact_below {A C D : Chains} (s : ShortExact A C D) (n : Nat)
    (hC : C.ExactAt n) (hD : D.ExactAt (n+1)) : A.ExactAt n := by
  intro a ha
  obtain ⟨y, hy⟩ := hC (s.incl.f a) (s.incl.cycle ha)
  have hpy : D.Cycle (s.proj.f y) := by
    change D.d n (s.proj.f y) = D.zero n
    rw [← s.proj.chain, hy, s.zero]
  obtain ⟨u, hu⟩ := hD (s.proj.f y) hpy
  obtain ⟨v, hv⟩ := s.onto u
  let w := C.add y (C.d (n+1) v)
  have hw : s.proj.f w = D.zero (n+1) := by
    dsimp only [w]
    rw [s.proj.add, s.proj.chain, hv, hu, D.add_self]
  obtain ⟨b, hb⟩ := s.kernel w hw
  refine ⟨b, s.injective ?_⟩
  rw [s.incl.chain, hb]
  change C.d n (C.add y (C.d (n+1) v)) = s.incl.f a
  rw [C.d_add, C.dd, hy, C.add_zero]

structure Retract (D A : Chains) where
  sec : Map D A
  ret : Map A D
  split : {n : Nat} → (x : D.C n) → ret.f (sec.f x) = x

theorem retract_exact {D A : Chains} (r : Retract D A) (n : Nat)
    (h : A.ExactAt n) : D.ExactAt n := by
  intro x hx
  obtain ⟨y, hy⟩ := h (r.sec.f x) (r.sec.cycle hx)
  refine ⟨r.ret.f y, ?_⟩
  rw [← r.ret.chain, hy, r.split]

/-- Instantiate D as the image of the norm 1+g and A as
fixed-simplex chains ⊕ D. -/
theorem descent {A C D : Chains} (s : ShortExact A C D)
    (r : Retract D A) (top : Nat)
    (bounded : ∀ n, top ≤ n → D.ExactAt n)
    (acyclic : ∀ n, C.ExactAt n) : ∀ n, A.ExactAt n := by
  have allD : ∀ k n, top ≤ n+k → D.ExactAt n := by
    intro k
    induction k with
    | zero =>
      intro n hn
      exact bounded n (by omega)
    | succ k ih =>
      intro n hn
      exact retract_exact r n
        (kernel_exact_below s n (acyclic n) (ih (n+1) (by omega)))
  intro n
  exact kernel_exact_below s n (acyclic n) (allD top (n+1) (by omega))

theorem fixed_exact {F A C D : Chains} (s : ShortExact A C D)
    (r : Retract D A) (f : Retract F A) (top : Nat)
    (bounded : ∀ n, top ≤ n → D.ExactAt n)
    (acyclic : ∀ n, C.ExactAt n) : ∀ n, F.ExactAt n :=
  fun n => retract_exact f n (descent s r top bounded acyclic n)

#print axioms fixed_exact

end Zaremsky.Smith
