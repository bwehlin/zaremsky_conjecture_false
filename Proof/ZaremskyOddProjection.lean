import ZaremskyCubicOrthogonal

namespace Zaremsky.OddProjection
open scoped BigOperators
open Zaremsky.CubicSlices Zaremsky.CubicOrthogonal Zaremsky.AffineBaseline
open Zaremsky.CubicNormalForm Zaremsky.QuadraticWeight

variable {A : Type*} [Fintype A] [AddCommGroup A]

def odd (r : A × Bit → Bit) (x : A) : Bit := r (x,0)+r (x,1)
def double (r : A × Bit → Bit) (x : A) : Bit := r (x,0)*r (x,1)
def upper (r : A × Bit → Bit) (x : A) : Bit := r (x,1)

private theorem sum_bit (g : Bit→Bit) : (∑ b,g b)=g 0+g 1 := by
  classical
  have h : (Finset.univ : Finset Bit)={0,1} := by
    ext b
    exact (by decide : ∀ b : Bit,b∈Finset.univ ↔ b∈({0,1}:Finset Bit)) b
  rw [h,Finset.sum_insert (by decide),Finset.sum_singleton]

omit [AddCommGroup A] in
private theorem split (h : A × Bit → Bit) :
    (∑ x,h x)=∑ a : A,(h (a,0)+h (a,1)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun a _=>sum_bit (fun b=>h (a,b)))

/-- The odd-occupancy projection preserves cubic orthogonality. -/
theorem odd_orthogonal (r : A × Bit→Bit) (hr : Orthogonal 3 r) :
    Orthogonal 3 (odd r) := by
  intro f hf
  have h := hr (fun x=>f x.1) (by
    simpa only [zero_add,AddMonoidHom.coe_fst] using degree_affine_pull 3 hf (AddMonoidHom.fst A Bit) 0)
  rw [split] at h
  simpa only [odd,add_mul] using h

/-- Selecting the upper endpoint loses exactly one degree of
orthogonality. -/
theorem upper_orthogonal (r : A × Bit→Bit) (hr : Orthogonal 3 r) :
    Orthogonal 2 (upper r) := by
  intro f hf
  have hf' : degree 2 (fun x : A × Bit=>f x.1) := by
    simpa only [zero_add,AddMonoidHom.coe_fst] using degree_affine_pull 2 hf (AddMonoidHom.fst A Bit) 0
  have h := hr (fun x=>x.2*f x.1) (degree_mul_linear 2 hf' (AddMonoidHom.snd A Bit))
  rw [split] at h
  simpa only [zero_mul,one_mul,mul_zero,zero_add,upper] using h

private theorem weight_as_sum {X : Type*} [Fintype X] (q : X→Bit) :
    weight q=∑ x, if q x=1 then 1 else (0:Nat) := by
  unfold weight
  rw [Finset.card_filter]

omit [AddCommGroup A] in
/-- The size drops by exactly two for every doubled fiber. -/
theorem size (r : A × Bit→Bit) : weight r=weight (odd r)+2*weight (double r) := by
  simp only [weight_as_sum,Fintype.sum_prod_type,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hb (x : Bit) : x=0 ∨ x=1 := (by decide : ∀ x : Bit,x=0 ∨ x=1) x
  have h : (∑ b : Bit, if r (a,b)=1 then 1 else (0:Nat)) =
      (if r (a,0)=1 then 1 else 0)+(if r (a,1)=1 then 1 else 0) := by
    classical
    have he : (Finset.univ : Finset Bit)={0,1} := by
      ext b
      exact (by decide : ∀ b : Bit,b∈Finset.univ ↔ b∈({0,1}:Finset Bit)) b
    rw [he,Finset.sum_insert (by decide),Finset.sum_singleton]
  rw [h]
  rcases hb (r (a,0)) with h0|h0 <;> rcases hb (r (a,1)) with h1|h1 <;>
    simp [odd,double,h0,h1,show (1:Bit)+1=0 by decide]

/-- An affine form vanishing at every odd fiber is orthogonal on
the doubled centers to every affine evaluation. This is the stronger
inclusion used in the short-mask rank arguments. -/
theorem normal_pairing_zero (r : A × Bit→Bit) (hr : Orthogonal 3 r)
    (a b : A→+Bit) (c d : Bit) (ha : ∀ x, odd r x=1 → a x+c=0) :
    ∑ x, double r x * ((a x+c)*(b x+d))=0 := by
  have hdeg : degree 1 (fun x=>b x+d) := by
    simpa only [mul_one] using degree_mul_affine 0 (degree_const 0 (1:Bit)) b d
  have h := upper_orthogonal r hr (fun x=>(a x+c)*(b x+d)) (degree_mul_affine 1 hdeg a c)
  refine Eq.trans (Finset.sum_congr rfl (fun x _=>?_)) h
  have hb : ∀ z : Bit,z=0 ∨ z=1 := by decide
  rcases hb (r (x,1)) with h1|h1
  · simp [double,upper,h1]
  rcases hb (r (x,0)) with h0|h0
  · have H := ha x (by simp [odd,h0,h1])
    simp [double,upper,h0,h1,H]
  · simp [double,upper,h0,h1]

#print axioms odd_orthogonal
#print axioms size
#print axioms normal_pairing_zero
end Zaremsky.OddProjection
