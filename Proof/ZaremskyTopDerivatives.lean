import ZaremskyTriangularDegree

namespace Zaremsky.TopDerivatives
open Zaremsky.AffineBaseline Zaremsky.CubicSlices

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

def iter : List V → (V → Bit) → (V → Bit)
  | [], f => f
  | a::l, f => d a (iter l f)

theorem iter_comm (t : V) (l : List V) (f : V → Bit) :
    iter l (d t f) = d t (iter l f) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [iter,ih]
    exact commute a t (iter l f)

theorem iter_degree (r : Nat) (l : List V) (f : V → Bit)
    (hf : degree (l.length+r) f) : degree r (iter l f) := by
  induction l generalizing f with
  | nil => simpa only [List.length_nil,zero_add,iter] using hf
  | cons a l ih =>
    change degree r (d a (iter l f))
    rw [← iter_comm]
    have h : degree (l.length+r+1) f := by simpa only [List.length_cons,Nat.succ_add] using hf
    exact ih _ (h a)

theorem iter_pull (l : List W) (f : V → Bit) (M : W →+ V) (b : V) :
    iter l (fun x => f (b+M x)) = fun x => iter (l.map M) f (b+M x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext x
    simp only [iter,ih,d,List.map_cons,map_add,add_assoc]

theorem iter_is_zero_on_slice (l : List W) (f : V → Bit) (M : W →+ V) (b : V)
    (hz : ∀ x, f (b+M x)=0) :
    ∀ x, iter (l.map M) f (b+M x)=0 := by
  have h := iter_pull l f M b
  rw [funext hz] at h
  intro x
  rw [← congrFun h]
  have he (l : List W) : iter l (fun _ => (0:Bit)) = fun _ => 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [iter,ih]
      rfl
  rw [he]

/-- The highest directional derivative in a zero-flat slice has
additive dependence on the displacement parameter. -/
theorem slice_top_additive (l : List W) {f : V → Bit}
    (hf : degree (l.length+1) f)
    (M : W →+ V) (b : V) (hz : ∀ x, f (b+M x)=0) (x : W) :
    ∃ L : V →+ Bit, ∀ t, L t =
      iter l (fun w => f (b+M w+t)) x := by
  have hD : degree 1 (iter (l.map M) f) := by
    apply iter_degree
    rw [List.length_map]
    exact hf
  obtain ⟨L,hL⟩ := derivative_additive_of_degree_one hD (b+M x)
  refine ⟨L,fun t => ?_⟩
  have h := congrFun (iter_pull l f M (b+t)) x
  simp only [add_right_comm b t] at h
  rw [hL,d,iter_is_zero_on_slice l f M b hz,add_zero]
  exact h.symm

/-- Directional differentiation twice along the same binary vector
vanishes, which is the alternating property of the top degree form. -/
theorem repeated_dir (t : V) (ht : t+t=0) (f : V → Bit) : d t (d t f) = fun _ => 0 := by
  funext x
  simp only [d,add_assoc,ht,add_zero]
  have hb (a b : Bit) : (a+b)+(b+a)=0 := by revert a b; decide
  simpa only [add_assoc] using hb (f x) (f (x+t))

theorem iter_perm {l m : List V} (p : l.Perm m) (f : V → Bit) :
    iter l f = iter m f := by
  induction p with
  | nil => rfl
  | cons a h ih => simp only [iter,ih]
  | swap x y l => exact commute y x (iter l f)
  | trans h q ih ih' => exact ih.trans ih'

theorem iter_top_constant (l : List V) (f : V → Bit) (hf : degree l.length f) :
    ∀ x y, iter l f x = iter l f y := by
  have h : degree (l.length+0) f := hf
  exact iter_degree 0 l f h

theorem iter_top_add (l : List V) (f : V → Bit) (hf : degree (l.length+1) f)
    (x : V) :
    ∃ L : V →+ Bit, ∀ t, L t = iter (t::l) f x :=
  derivative_additive_of_degree_one (iter_degree 1 l f hf) x

theorem iter_repeat (t : V) (ht : t+t=0) (l : List V) (f : V → Bit) :
    iter (t::t::l) f = fun _ => 0 := repeated_dir t ht (iter l f)

/-- The entire function on a parallel slice drops one degree, in
arbitrary affine coordinates, whenever the base slice vanishes. -/
theorem slice_degree_drop (r : Nat) {f : V → Bit} (hf : degree (r+1) f)
    (A : W →+ V) (b : V) (hz : ∀ x, f (b+A x)=0) (t : V) :
    degree r (fun x => f (b+A x+t)) := by
  have h := degree_affine_pull r (hf t) A b
  simpa only [d,hz,add_zero] using h

#print axioms iter_degree
#print axioms slice_top_additive
#print axioms repeated_dir
#print axioms iter_perm
#print axioms iter_top_add
end Zaremsky.TopDerivatives
