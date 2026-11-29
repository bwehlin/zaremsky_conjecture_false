import ZaremskyEighthMask

namespace Zaremsky.CubicOrthogonal
open scoped BigOperators
open Zaremsky.CubicSlices Zaremsky.CubicNormalForm Zaremsky.AffineBaseline Zaremsky.VolumeForms
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer Zaremsky.MaskChart

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem degree_mul_affine (n : Nat) {f : A→Bit} (hf : degree n f)
    (l : A→+Bit) (c : Bit) : degree (n+1) (fun x => (l x+c)*f x) := by
  have H : (fun x => (l x+c)*f x) = (fun x => l x*f x+c*f x) := by
    funext x
    rw [add_mul]
  rw [H]
  exact degree_add _ (degree_mul_linear n hf l) (degree_weak n (degree_scale n hf c))

/-- Binary directional degree obeys the usual product bound. -/
theorem degree_mul (n m : Nat) {f g : A→Bit} (hf : degree n f) (hg : degree m g) :
    degree (n+m) (fun x=>f x*g x) := by
  generalize hk : n+m=k
  induction k using Nat.strong_induction_on generalizing n m f g with
  | ind k ih =>
    subst k
    cases n with
    | zero =>
      have h (x : A) : f x*g x=f 0*g x := by rw [hf x 0]
      simpa only [h,Nat.zero_add] using degree_scale m hg (f 0)
    | succ n =>
      cases m with
      | zero =>
        have h (x : A) : f x*g x=g 0*f x := by rw [hg x 0,mul_comm]
        simpa only [h,Nat.add_zero] using degree_scale (n+1) hf (g 0)
      | succ m =>
        change degree ((n+1+m)+1) (fun x=>f x*g x)
        intro t
        have h : d t (fun x=>f x*g x)=
            (fun x=>d t f x*g (x+t)+f x*d t g x) := by
          funext x
          simp only [d]
          ring_nf
          have h : f x*g (x+t)+f x*g (x+t)=0 := binary_add_self _
          linear_combination -h
        have hshift : degree (m+1) (fun x=>g (x+t)) := by
          simpa only [AddMonoidHom.id_apply,add_comm] using degree_affine_pull (m+1) hg (AddMonoidHom.id A) t
        rw [h]
        have hL := ih (n+(m+1)) (by omega) n (m+1) (hf t) hshift rfl
        have hR := ih (n+1+m) (by omega) (n+1) m hf (hg t) rfl
        exact degree_add _ (show degree (n+1+m) (fun x=>d t f x*g (x+t)) from by
          rwa [show n+1+m=n+(m+1) by omega]) hR

private theorem sum_bit (g : Bit→Bit) : (∑ b,g b)=g 0+g 1 := by
  classical
  have h : (Finset.univ : Finset Bit)={0,1} := by
    ext b
    exact (by decide : ∀ b : Bit,b∈Finset.univ ↔ b∈({0,1}:Finset Bit)) b
  rw [h,Finset.sum_insert (by decide),Finset.sum_singleton]

private theorem split_cube (n : Nat) (g : Cube (n+1)→Bit) :
    (∑ x,g x)=∑ y : Cube n,(g (Fin.cons 0 y)+g (Fin.cons 1 y)) := by
  classical
  rw [←Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1)=>Bit))
    (fun z => g (Fin.cons z.1 z.2)) g (fun _ => rfl),Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  exact sum_bit (fun b=>g (Fin.cons b y))

/-- A function of degree one below the number of binary coordinates
has zero total over the cube. -/
theorem sum_zero_cube (n : Nat) (f : Cube (n+1)→Bit) (hf : degree n f) :
    ∑ x,f x=0 := by
  classical
  induction n with
  | zero =>
    rw [split_cube]
    apply Finset.sum_eq_zero
    intro y _
    rw [hf (Fin.cons 0 y) (Fin.cons 1 y), binary_add_self]
  | succ n ih =>
    let t : Cube (n+2) := Fin.cons 1 0
    let e : Cube (n+1)→+Cube (n+2) :=
      {toFun := fun y => Fin.cons (0:Bit) y,map_zero' := by ext i; cases i using Fin.cases <;> simp [Pi.add_apply,Fin.cons_succ,Fin.cons_zero],
        map_add' := by intro x y; ext i; cases i using Fin.cases <;> simp [Pi.add_apply,Fin.cons_succ,Fin.cons_zero]}
    have ht (y : Cube (n+1)) : e y+t=Fin.cons 1 y := by
      ext i
      cases i using Fin.cases <;> simp [e,t,Pi.add_apply,Fin.cons_succ,Fin.cons_zero]
    have hg := degree_affine_pull n (hf t) e 0
    simp only [zero_add] at hg
    have hEq (y : Cube (n+1)) : f (Fin.cons 0 y)+f (Fin.cons 1 y)=d t f (e y) := by
      rw [d,ht,add_comm]
      rfl
    rw [split_cube]
    simpa only [hEq] using ih (fun y => d t f (e y)) hg

def Orthogonal [Fintype A] (n : Nat) (r : A→Bit) : Prop :=
  ∀ (f : A→Bit), degree n f → (∑ x, r x*f x)=0

/-- Multiply an orthogonal mask by an affine selector: orthogonality
loses one degree, with no assumption about the slice's cardinality. -/
theorem slice [Fintype A] {r : A→Bit} {n : Nat} (hr : Orthogonal (n+1) r)
    (l : A→+Bit) (c : Bit) : Orthogonal n (fun x=>r x*(l x+c)) := by
  intro f hf
  simpa only [mul_assoc] using hr _ (degree_mul_affine n hf l c)

theorem mask_orthogonal (F : Word→Int) (hd : degree 10 (mask F 2048)) :
    Orthogonal 3 (mask F 2048) := by
  intro f hf
  -- Replace the product bound with the general directional Leibniz rule.
  apply sum_zero_cube 13
  exact degree_mul 10 3 hd hf

#print axioms sum_zero_cube
end Zaremsky.CubicOrthogonal
