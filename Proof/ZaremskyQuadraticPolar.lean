import ZaremskyQuadraticWalsh

namespace Zaremsky.QuadraticPolar
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.TailContainer

variable {W U : Type*} [AddCommGroup W] [AddCommGroup U]
def hasPolar (q : W → Bit) : Prop :=
  ∃ B : W →+ (W →+ Bit), ∀ x t, B t x = q (x+t) + q x + q t + q 0

theorem pull (q : U → Bit) (h : hasPolar q) (f : W →+ U) : hasPolar (fun x => q (f x)) := by
  obtain ⟨B,hB⟩ := h
  let pullHom : (U →+ Bit) →+ (W →+ Bit) :=
    { toFun := fun b => b.comp f, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨pullHom.comp (B.comp f), ?_⟩
  intro x t
  change B (f t) (f x) = _
  rw [hB]; simp only [map_add,map_zero]

theorem add (q r : W → Bit) (hq : hasPolar q) (hr : hasPolar r) :
    hasPolar (fun x => q x + r x) := by
  obtain ⟨B,hB⟩ := hq
  obtain ⟨C,hC⟩ := hr
  refine ⟨B+C,?_⟩
  intro x t
  change B t x + C t x = _
  rw [hB,hC]
  ring

theorem constant (c : Bit) : hasPolar (fun _ : W => c) := by
  refine ⟨0,?_⟩
  have h : ∀ a : Bit, (0:Bit) = a+a+a+a := by decide
  intro x t
  exact h c

theorem head_affine_prod (a b : W →+ Bit) (c : Bit) :
    hasPolar (fun x => a x * (c+b x)) := by
  let B : W →+ (W →+ Bit) :=
    { toFun := fun t =>
        { toFun := fun x => a t * b x + b t * a x
          map_zero' := by simp
          map_add' := by intro x y; simp only [map_add]; ring }
      map_zero' := by ext x; simp
      map_add' := by
        intro x y
        ext t
        change a (x+y)*b t+b (x+y)*a t = (a x*b t+b x*a t)+(a y*b t+b y*a t)
        simp only [map_add]
        ring }
  refine ⟨B,?_⟩
  intro x t
  change a t*b x + b t*a x = a (x+t)*(c+b (x+t)) + a x*(c+b x) + a t*(c+b t) + a 0*(c+b 0)
  simp only [map_add,map_zero,zero_mul,add_zero]
  have h : ∀ ax at' bx bt c : Bit,
      at'*bx+bt*ax = (ax+at')*(c+(bx+bt)) + ax*(c+bx) + at'*(c+bt) := by decide
  exact h _ _ _ _ _

def bitsWord {n : Nat} (v : Fin n → Bit) : Word := List.ofFn (fun i => encodeBool (v i))

private theorem mul_bit (x : Bit) (c : Int) :
    ((if encodeBool x then c else 0 : Int) : Bit) = x * (c : Bit) := by
  have h : ∀ x : Bit, x=0 ∨ x=1 := by decide
  rcases h x with hh | hh <;> simp [hh,encodeBool,show (0:Bit) ≠ 1 by decide]

private theorem bitLinear_add (n : Nat) (cs : List Int) (v w : Fin n → Bit) :
    (bitLinear cs (bitsWord (v+w)) : Bit) =
      (bitLinear cs (bitsWord v) : Bit) + (bitLinear cs (bitsWord w) : Bit) := by
  induction n generalizing cs with
  | zero => cases cs <;> simp [bitsWord,List.ofFn_zero,bitLinear]
  | succ n ih =>
    cases cs with
    | nil => simp [bitLinear]
    | cons c cs =>
      simp only [bitsWord,List.ofFn_succ,bitLinear,Int.cast_add,mul_bit,Pi.add_apply]
      have h := ih cs (fun i => v i.succ) (fun i => w i.succ)
      change _ = _ at h
      rw [show (bitLinear cs (List.ofFn (fun i : Fin n => encodeBool (v i.succ + w i.succ))):Bit) =
        (bitLinear cs (List.ofFn (fun i : Fin n => encodeBool (v i.succ))):Bit) +
        (bitLinear cs (List.ofFn (fun i : Fin n => encodeBool (w i.succ))):Bit) from h]
      ring

private def line (n : Nat) (cs : List Int) : (Fin n → Bit) →+ Bit :=
  { toFun := fun v => (bitLinear cs (bitsWord v) : Bit)
    map_add' := bitLinear_add n cs
    map_zero' := by
      have h := bitLinear_add n cs 0 0
      rw [zero_add] at h
      exact (add_right_inj _).mp (h.symm.trans (add_zero _).symm) }

private def tail (n : Nat) : (Fin (n+1) → Bit) →+ (Fin n → Bit) :=
  { toFun := fun v i => v i.succ, map_zero' := rfl, map_add' := fun _ _ => rfl }

private def head (n : Nat) : (Fin (n+1) → Bit) →+ Bit :=
  { toFun := fun v => v 0, map_zero' := rfl, map_add' := fun _ _ => rfl }

/-- The triangular quadratic representation from finite differences gives
an honest additive polar form on the bit vector group. -/
theorem quad_hasPolar {n : Nat} (q : Quad n) :
    hasPolar (fun v : Fin n → Bit => (q.eval (bitsWord v) : Bit)) := by
  induction q with
  | constant c => exact constant (c : Bit)
  | @step n q c cs hlen ih =>
    have h := add _ _
      (pull _ ih (tail n))
      (head_affine_prod (head n) ((line n cs).comp (tail n)) (c:Bit))
    convert h using 1
    funext v
    change (Quad.eval (.step q c cs hlen) (List.ofFn (fun i => encodeBool (v i))) : Bit) = _
    rw [List.ofFn_succ,Quad.eval,Int.cast_add]
    change _ + ((if encodeBool (v 0) then c+bitLinear cs (bitsWord (tail n v)) else 0 : Int):Bit) =
      _ + (v 0)*((c:Bit)+(bitLinear cs (bitsWord (tail n v)):Bit))
    rw [mul_bit,Int.cast_add]
    rfl

#print axioms quad_hasPolar
end Zaremsky.QuadraticPolar
