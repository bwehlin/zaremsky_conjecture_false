import ZaremskyDenominatorTen
import ZaremskyQuadraticPolar

namespace Zaremsky.CubicSlices
open Zaremsky.Fourier Zaremsky.DenominatorTen Zaremsky.QuadraticPolar Zaremsky.AffineBaseline Zaremsky.TailContainer

variable {V U : Type*} [AddCommGroup V] [AddCommGroup U]

def d (t : V) (f : V → Bit) (x : V) := f (x+t) + f x

def degree : Nat → (V → Bit) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ t, degree n (d t f)

private theorem two_eq (a : Bit) : a+a=0 := by revert a; decide

theorem degree_add (n : Nat) {f g : V → Bit} (hf : degree n f)
    (hg : degree n g) : degree n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x y => congrArg₂ (·+·) (hf x y) (hg x y)
  | succ n ih =>
    intro t
    have he : d t (fun x => f x + g x) = fun x => d t f x + d t g x := by
      funext x
      unfold d
      ring
    rw [he]
    exact ih (hf t) (hg t)

theorem degree_const (n : Nat) (c : Bit) : degree n (fun _ : V => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro t
    have he : d t (fun _ : V => c) = fun _ => 0 := funext (fun _ => two_eq c)
    rw [he]
    exact ih 0

theorem degree_weak (n : Nat) {f : V → Bit} (hf : degree n f) : degree (n+1) f := by
  induction n generalizing f with
  | zero =>
    intro t x y
    unfold d
    rw [hf (x+t) x,hf (y+t) y,two_eq,two_eq]
  | succ n ih => exact fun t => ih (hf t)

theorem degree_affine_pull (n : Nat) {f : U → Bit} (hf : degree n f)
    (A : V →+ U) (b : U) : degree n (fun x => f (b+A x)) := by
  induction n generalizing f with
  | zero => exact fun _ _ => hf _ _
  | succ n ih =>
    intro t
    have he : d t (fun x => f (b+A x)) = fun x => d (A t) f (b+A x) := by
      funext x
      simp only [d,map_add,add_assoc]
    rw [he]
    exact ih (hf (A t))

theorem degree_scale (n : Nat) {f : V → Bit} (hf : degree n f) (c : Bit) :
    degree n (fun x => c*f x) := by
  induction n generalizing f with
  | zero => exact fun x y => congrArg (c*·) (hf x y)
  | succ n ih =>
    intro t
    have he : d t (fun x => c*f x) = fun x => c*d t f x := by
      funext x
      simp only [d,mul_add]
    rw [he]
    exact ih (hf t)

theorem degree_mul_linear (n : Nat) {f : V → Bit} (hf : degree n f) (A : V →+ Bit) :
    degree (n+1) (fun x => A x*f x) := by
  induction n generalizing f with
  | zero =>
    intro t x y
    simp only [d,map_add,hf _ (0:V)]
    have he (a b c : Bit) : (a+b)*c+a*c = b*c := by revert a b c; decide
    rw [he,he]
  | succ n ih =>
    intro t
    have he : d t (fun x => A x*f x) =
        fun x => A x*d t f x + A t*f (x+t) := by
      funext x
      simp only [d,map_add]
      ring
    rw [he]
    apply degree_add _ (ih (hf t))
    apply degree_scale
    simpa only [AddMonoidHom.id_apply,add_comm] using
      degree_affine_pull (n+1) hf (AddMonoidHom.id V) t

theorem degree_two_of_polar {q : V → Bit} (hq : hasPolar q) : degree 2 q := by
  obtain ⟨B,hB⟩ := hq
  intro t s x y
  have he (x : V) : d t q x = B t x + q t + q 0 := by
    simp only [d,hB]
    have h (a b c e : Bit) : a+b = a+b+c+e+c+e := by revert a b c e; decide
    exact h _ _ _ _
  change d t q (x+s) + d t q x = d t q (y+s) + d t q y
  simp only [he,map_add]
  have h (a b c e : Bit) : a+b+c+e+(a+c+e) = b := by revert a b c e; decide
  rw [h,h]

private def tail (n : Nat) : (Fin (n+1) → Bit) →+ (Fin n → Bit) :=
  { toFun := fun v i => v i.succ, map_zero' := rfl, map_add' := fun _ _ => rfl }

private def head (n : Nat) : (Fin (n+1) → Bit) →+ Bit :=
  { toFun := fun v => v 0, map_zero' := rfl, map_add' := fun _ _ => rfl }

theorem cubic_degree {n : Nat} (c : Cubic n) :
    degree 3 (fun v : Fin n → Bit => (c.eval (bitsWord v) : Bit)) := by
  induction c with
  | constant b => exact degree_const 3 (b : Bit)
  | @step n c q ih =>
    have ha := degree_affine_pull 3 ih (tail n) 0
    simp only [zero_add] at ha
    have hb := degree_affine_pull 2 (degree_two_of_polar (quad_hasPolar q)) (tail n) 0
    simp only [zero_add] at hb
    have hh := degree_add 3 ha (degree_mul_linear 2 hb (head n))
    convert hh using 1
    funext v
    simp only [bitsWord,List.ofFn_succ,Cubic.eval,Int.cast_add]
    change _ + ((if encodeBool (v 0) then q.eval (bitsWord (tail n v)) else 0 : Int):Bit) =
      _ + v 0 * (q.eval (bitsWord (tail n v)):Bit)
    have hc : ∀ b : Bit, b=0 ∨ b=1 := by decide
    rcases hc (v 0) with hz | hz <;> simp [hz,encodeBool,tail,show (1:Bit) ≠ 0 by decide] <;> rfl

/-- All translates of a zero slice of a cubic are quadratic in its
direction space, regardless of the coordinates chosen for that space. -/
theorem slice_degree_two {f : V → Bit} (hf : degree 3 f)
    (W : U →+ V) (b : V) (hz : ∀ x, f (b+W x) = 0) (t : V) :
    degree 2 (fun x => f (b+W x+t)) := by
  have h := degree_affine_pull 2 (hf t) W b
  simpa only [d,hz,add_zero] using h

theorem commute (t s : V) (f : V → Bit) : d t (d s f) = d s (d t f) := by
  funext x
  simp only [d,add_assoc]
  rw [add_comm t s]
  ring

private theorem direction_add (f : V → Bit) (t s x : V) :
    d (t+s) f x = d t f x + d s f x + d t (d s f) x := by
  simp only [d,add_assoc]
  have h (a b c e : Bit) : a+b = (c+b)+(e+b)+((a+c)+(e+b)) := by
    revert a b c e; decide
  simpa only [add_assoc] using h (f (x+(t+s))) (f x) (f (x+t)) (f (x+s))

theorem d_zero_of_constant {f : V → Bit} (hf : degree 0 f) (t x : V) :
    d t f x = 0 := by
  change f (x+t) + f x = 0
  rw [hf (x+t) x,two_eq]

theorem derivative_additive_of_degree_one {f : V → Bit} (hf : degree 1 f) (x : V) :
    ∃ L : V →+ Bit, ∀ t, L t = d t f x := by
  refine ⟨{ toFun := fun t => d t f x, map_zero' := ?_, map_add' := ?_ },fun _ => rfl⟩
  · simp only [d,add_zero,two_eq]
  · intro t s
    rw [direction_add,d_zero_of_constant (hf s),add_zero]

/-- Coordinate-free converse: degree two gives a bilinear polar form. -/
theorem polar_of_degree_two {f : V → Bit} (hf : degree 2 f) : hasPolar f := by
  choose L hL using (fun t => derivative_additive_of_degree_one (hf t) 0)
  refine ⟨{ toFun := L, map_zero' := ?_, map_add' := ?_ },?_⟩
  · ext x
    rw [hL,commute]
    simp only [d,add_zero,two_eq,AddMonoidHom.zero_apply]
  · intro t s
    ext x
    change L (t+s) x = L t x + L s x
    simp only [hL,commute x]
    obtain ⟨M,hM⟩ := derivative_additive_of_degree_one (hf x) 0
    simp only [← hM,map_add]
  · intro x t
    change L t x = _
    rw [hL]
    simp only [d,zero_add]
    ring

/-- The polars of parallel slices of a cubic add in the displacement
parameter when the base slice is zero. -/
theorem slice_polar_add {f : V → Bit} (hf : degree 3 f)
    (W : U →+ V) (b : V) (hz : ∀ x, f (b+W x) = 0) :
    ∃ B : V →+ (U →+ (U →+ Bit)), ∀ t x y,
      B t y x =
        f (b+W (x+y)+t) + f (b+W x+t) + f (b+W y+t) + f (b+t) := by
  choose P hP using (fun t => polar_of_degree_two (slice_degree_two hf W b hz t))
  have he (t : V) (x y : U) : P t y x = d t (d (W x) (d (W y) f)) b := by
    rw [hP]
    simp only [d,map_add,map_zero,add_zero,add_assoc, hz 0,
      show f b = 0 by simpa only [map_zero,add_zero] using hz 0]
    have ht (v : U) : f (b + W v) = 0 := hz v
    rw [show b + (W x + W y) = b + W (x+y) by rw [map_add],
      ht,ht,ht]
    simp only [add_zero]
    ring_nf
    simp only [add_left_comm,add_comm,add_assoc]
  refine ⟨{ toFun := P, map_zero' := ?_, map_add' := ?_ },?_⟩
  · ext y x
    simp only [he,d,add_zero,two_eq,AddMonoidHom.zero_apply]
  · intro t s
    ext y x
    change P (t+s) y x = P t y x + P s y x
    simp only [he]
    obtain ⟨L,hL⟩ := derivative_additive_of_degree_one (hf (W y) (W x)) b
    simp only [← hL,map_add]
  · intro t x y
    show P t y x = _
    simpa only [map_zero,add_zero] using hP t x y

#print axioms cubic_degree
#print axioms slice_degree_two
#print axioms slice_polar_add
end Zaremsky.CubicSlices
