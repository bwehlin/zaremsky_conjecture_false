import ZaremskyCubicPlane

namespace Zaremsky.CubicTwoFlat
open Zaremsky.AffineBaseline Zaremsky.CubicSlices
variable {W : Type*} [AddCommGroup W]

/-- On a two-plane of slice parameters, the interaction between the
two directions is affine on the base space. -/
theorem interaction_affine (f : W × (Bit × Bit) → Bit)
    (hf : degree 3 f) (hz : ∀ x, f (x,0) = 0) :
    ∃ (c : Bit) (L : W →+ Bit), ∀ (x : W) (s t : Bit),
      f (x,(s,t)) = s * f (x,(1,0)) + t * f (x,(0,1)) + s*t*(c+L x) := by
  let u : W × (Bit × Bit) := (0,(1,0))
  let v : W × (Bit × Bit) := (0,(0,1))
  let T : W →+ (W × (Bit × Bit)) := AddMonoidHom.inl _ _
  let g (x : W) := d u (d v f) (T x)
  have hg : degree 1 g := by
    simpa only [zero_add] using degree_affine_pull 1 (hf v u) T 0
  obtain ⟨L,hL⟩ := derivative_additive_of_degree_one hg 0
  refine ⟨g 0,L,?_⟩
  have hl (x : W) : g 0 + L x = g x := by
    rw [hL]
    change g 0 + (g (0+x) + g 0) = g x
    rw [zero_add]
    have h (a b : Bit) : a+(b+a)=b := by revert a b; decide
    exact h _ _
  have he (x : W) : g x = f (x,(1,1)) + f (x,(1,0)) + f (x,(0,1)) := by
    change f ((x,0)+u+v) + f ((x,0)+u) + (f ((x,0)+v)+ f (x,0)) = _
    simp only [u,v,Prod.mk_add_mk,add_zero,zero_add,hz]
  intro x s t
  rw [hl,he]
  have h (s t a b c : Bit) :
      (if s=0 then if t=0 then 0 else b else if t=0 then a else c) =
        s*a+t*b+s*t*(c+a+b) := by revert s t a b c; decide
  have hb (a : Bit) : a=0 ∨ a=1 := by revert a; decide
  rcases hb s with rfl | rfl <;> rcases hb t with rfl | rfl <;>
    simp only [zero_mul,mul_zero,one_mul,zero_add,add_zero]
  · exact hz x
  · simpa only [ite_eq_right (show (1:Bit) ≠ 0 by decide),one_mul] using
      h 1 1 (f (x,(1,0))) (f (x,(0,1))) (f (x,(1,1)))

/-- The algebra in the codimension-two classification, after the constant
has been identified by taking the sign of the exceptional slice's bias. -/
theorem complete_two_squares (s t a b c d la μ ρ σ : Bit) :
    s*a*b + t*c*d + s*t*(μ*a+la*b+σ*c+ρ*d+(la*μ+ρ*σ)) =
      s*(a+la*t)*(b+μ*t)+t*(c+ρ*s)*(d+σ*s) := by
  have h (a : Bit) : a*a=a := by revert a; decide
  rw [show s * (a + la*t) * (b + μ*t) =
    s*a*b+s*t*(μ*a+la*b)+s*la*μ*(t*t) by ring,
    show t * (c + ρ*s) * (d + σ*s) =
    t*c*d+s*t*(σ*c+ρ*d)+t*ρ*σ*(s*s) by ring,h,h]
  ring

/-- A minimum quadratic slice is the product of two affine linear
factors, with an explicitly surjective map to the two linear coordinates. -/
theorem min_two_factors [Fintype W] (q : W → Bit)
    (hq : degree 2 q) (he : ∀ x : W, x+x=0)
    (hm : 4 * QuadraticWeight.weight q = Fintype.card W) :
    ∃ (l m : W →+ Bit) (c d : Bit),
      Function.Surjective (fun x => (l x,m x)) ∧
      (∀ x, q x = (c+l x)*(d+m x)) := by
  obtain ⟨B,hB⟩ := polar_of_degree_two hq
  obtain ⟨b,_,hb,hi⟩ := QuadraticWeight.min_coset q B hB hm
  have hAlt (x : W) : B x x = 0 := by
    rw [hB,he]
    have h (a b : Bit) : a+b+b+a=0 := by revert a b; decide
    exact h _ _
  obtain ⟨u,v,hw,hvu,huv⟩ := RankTwoPolar.wedge B hAlt hi
  refine ⟨B v,B u,1 + B v b,1 + B u b,?_,?_⟩
  · rintro ⟨i,j⟩
    have h (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    rcases h i with rfl | rfl <;> rcases h j with rfl | rfl
    · exact ⟨0,Prod.ext (map_zero _) (map_zero _)⟩
    · exact ⟨v,Prod.ext (hAlt v) huv⟩
    · exact ⟨u,Prod.ext hvu (hAlt u)⟩
    · refine ⟨u+v,Prod.ext ?_ ?_⟩
      · change B v (u+v) = 1
        rw [map_add,hvu,hAlt,add_zero]
      · change B u (u+v) = 1
        rw [map_add,hAlt,huv,zero_add]
  · intro x
    have hk (t : W) : t ∈ B.ker ↔ B v t = 0 ∧ B u t = 0 := by
      constructor
      · intro ht
        exact ⟨RankTwoPolar.range_annihilates B hAlt _ ⟨v,rfl⟩ t ht,
          RankTwoPolar.range_annihilates B hAlt _ ⟨u,rfl⟩ t ht⟩
      · rintro ⟨h1,h2⟩
        change B t = 0
        ext y
        rw [hw t y,h1,h2,zero_mul,zero_mul,add_zero,AddMonoidHom.zero_apply]
    have H := (hb x).trans (hk (x-b))
    rw [map_sub,map_sub,sub_eq_zero,sub_eq_zero] at H
    have F (r a b c d : Bit) :
        (r=1 ↔ a=b ∧ c=d) → r=(1+b+a)*(1+d+c) := by
      revert r a b c d
      decide
    exact F _ _ _ _ _ H

#print axioms interaction_affine
#print axioms complete_two_squares
#print axioms min_two_factors
end Zaremsky.CubicTwoFlat
