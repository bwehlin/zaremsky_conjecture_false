import ZaremskyQuarticInterpolate

namespace Zaremsky.QuarticTwoFlats
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.TailContainer Zaremsky.CubicContractions Zaremsky.AffineFibers
open Zaremsky.TwoFlatObstruction Zaremsky.CubicLeading Zaremsky.QuarticInterpolate

variable {W : Type*} [AddCommGroup W]

/-- Once the exceptional slice is a disjoint sum, its factors can
be matched to the two minimum slices. The four slice values then
interpolate as two translated products with cross selectors. -/
theorem interpolate (q : W×(Bit×Bit) → Bit) (hzero : ∀ x, q (x,0)=0)
    (a b c d e f a' b' c' d' e' f' : W →+ Bit)
    (A B C D E F A' B' C' D' E' F' : Bit)
    (hF : Function.Surjective (coords a b c)) (hG : Function.Surjective (coords d e f))
    (hs : Function.Surjective ((coords a' b' c').prod (coords d' e' f')))
    (hA : ∀ x, q (x,(1,0))=(A+a x)*(B+b x)*(C+c x))
    (hB : ∀ x, q (x,(0,1))=(D+d x)*(E+e x)*(F+f x))
    (hC : ∀ x, q (x,(1,1))=(A'+a' x)*(B'+b' x)*(C'+c' x)+
      (D'+d' x)*(E'+e' x)*(F'+f' x))
    (hdeg : Zaremsky.CubicSlices.degree 4 q) :
    Function.Surjective ((coords a b c).prod (coords d e f)) ∧
    ∃ u v : W, ∀ x s t,
      q (x,(s,t)) =
        s*((A+a (x+(if t=0 then 0 else u)))*(B+b (x+(if t=0 then 0 else u)))*
          (C+c (x+(if t=0 then 0 else u)))) +
        t*((D+d (x+(if s=0 then 0 else v)))*(E+e (x+(if s=0 then 0 else v)))*
          (F+f (x+(if s=0 then 0 else v)))) := by
  have H (x y z : W) : volume a b c x y z+volume d e f x y z =
      volume a' b' c' x y z+volume d' e' f' x y z := by
    let s : Bit×Bit := (1,0)
    let t : Bit×Bit := (0,1)
    have h := QuarticSlices.top_add q hdeg hzero s t x y z
    rw [show s+t=(1,1) by decide,funext hA,funext hB,funext hC] at h
    simpa only [leading_add,leading_product] using h.symm
  obtain ⟨hjoint,hk⟩ := match_exception a b c d e f a' b' c' d' e' f' hF hG hs H
  refine ⟨hjoint,?_⟩
  have hass : Function.Surjective (coords a' b' c') := fun x => by
    obtain ⟨y,hy⟩ := hs (x,0)
    exact ⟨y,congrArg Prod.fst hy⟩
  have hbss : Function.Surjective (coords d' e' f') := fun x => by
    obtain ⟨y,hy⟩ := hs (0,x)
    exact ⟨y,congrArg Prod.snd hy⟩
  have HH : ∃ u v : W, ∀ x, q (x,(1,1)) =
      (A+a (x+u))*(B+b (x+u))*(C+c (x+u)) +
      (D+d (x+v))*(E+e (x+v))*(F+f (x+v)) := by
    rcases hk with ⟨hk₁,hk₂⟩|⟨hk₁,hk₂⟩
    · obtain ⟨u,hu⟩ := product_translate a b c a' b' c' A B C A' B' C' hF hass hk₁
      obtain ⟨v,hv⟩ := product_translate d e f d' e' f' D E F D' E' F' hG hbss hk₂
      exact ⟨u,v,fun x => by rw [hC,hu,hv]⟩
    · obtain ⟨u,hu⟩ := product_translate a b c d' e' f' A B C D' E' F' hF hbss hk₁
      obtain ⟨v,hv⟩ := product_translate d e f a' b' c' D E F A' B' C' hG hass hk₂
      exact ⟨u,v,fun x => by rw [hC,hu,hv,add_comm]⟩
  obtain ⟨u,v,HQ⟩ := HH
  refine ⟨u,v,fun x s t => ?_⟩
  have hb (a : Bit) : a=0 ∨ a=1 := by revert a; decide
  rcases hb s with rfl|rfl <;> rcases hb t with rfl|rfl <;>
    simp only [show (1:Bit)≠0 by decide,ite_true,ite_false,zero_mul,one_mul,zero_add,add_zero]
  · exact hzero x
  · exact hB x
  · exact hA x
  · exact HQ x

abbrev Quadruple := Bit × Trip
abbrev Eight := Quadruple × Quadruple

noncomputable section
local instance (U : Type) [AddCommGroup U] (M : V →+ U) : Fintype M.ker := Fintype.ofFinite _

/-- A quartic odd mask that is the symmetric difference of equal
codimension-four fibers with independent selectors is impossible. -/
theorem fiber_exclusion (f : Word → Int) (h0 : f FlatRemoval.origin=6)
    (hpos : ∀ x∈labels, 0≤walsh f x) (hpar : ∀ x∈labels, f x%2=w x%2)
    (M : V →+ Eight) (hM : Function.Surjective M) (b : V)
    (hmask : ∀ v : V, ((M v).1=(M b).1 ↔ (M v).2≠(M b).2) →
      (walsh f (encode v).val/32)%2=1) : False := by
  classical
  let M₁ := (AddMonoidHom.fst Quadruple Quadruple).comp M
  let M₂ := (AddMonoidHom.snd Quadruple Quadruple).comp M
  have h₁ : Function.Surjective M₁ := fun y => by
    obtain ⟨x,hx⟩ := hM (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have h₂ : Function.Surjective M₂ := fun y => by
    obtain ⟨x,hx⟩ := hM (0,y)
    exact ⟨x,congrArg Prod.snd hx⟩
  have hc4 : Nat.card Quadruple=16 := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_prod,ZMod.card]
  have hc8 : Nat.card Eight=256 := by rw [Nat.card_prod,hc4]
  have hk₁ : Nat.card M₁.ker=1024 := by have h := card_ker M₁ h₁; rw [hc4] at h; omega
  have hk₂ : Nat.card M₂.ker=1024 := by have h := card_ker M₂ h₂; rw [hc4] at h; omega
  have hk : Nat.card M.ker=64 := by have h := card_ker M hM; rw [hc8] at h; omega
  apply TwoFlatObstruction.impossible f (fiber M₁ b) (fiber M₂ b) 32 (by decide)
    (by rw [← Nat.card_eq_fintype_card,hk₁]; decide)
    (by rw [← Nat.card_eq_fintype_card,hk₂]; decide)
    (by rw [fiber_inter M b,card_fiber,hk]; decide) h0 hpos hpar
  intro a ha
  obtain ⟨v,rfl⟩ := Zaremsky.QuadraticMaskSpectrum.encode_surj a
  simp only [mem_fiber] at ha
  have he : ((M v).1=(M b).1) ↔ (M v).2≠(M b).2 := ha
  have ho := hmask v he
  have hh := hpos _ (encode v).property
  omega

/-- The two translated selector charts together keep their full
eight independent coordinates. -/
theorem selector_surj (F G : W →+ Trip)
    (hs : Function.Surjective (F.prod G)) (u v : W) (hu : u+u=0) (hv : v+v=0) :
    ∃ M : (W×(Bit×Bit)) →+ Eight, Function.Surjective M ∧
      ∀ x s t, M (x,(s,t)) =
        ((s,F (x+(if t=0 then 0 else u))),(t,G (x+(if s=0 then 0 else v)))) := by
  let S := (AddMonoidHom.fst Bit Bit).comp (AddMonoidHom.snd W (Bit×Bit))
  let T := (AddMonoidHom.snd Bit Bit).comp (AddMonoidHom.snd W (Bit×Bit))
  let U := F.comp ((AddMonoidHom.fst W (Bit×Bit)) + (CubicPlane.onBit u hu).comp T)
  let X := G.comp ((AddMonoidHom.fst W (Bit×Bit)) + (CubicPlane.onBit v hv).comp S)
  let M := (S.prod U).prod (T.prod X)
  have hM (x : W) (s t : Bit) : M (x,(s,t)) =
      ((s,F (x+(if t=0 then 0 else u))),(t,G (x+(if s=0 then 0 else v)))) := rfl
  refine ⟨M,?_,hM⟩
  rintro ⟨⟨s,p⟩,⟨t,q⟩⟩
  obtain ⟨x,hx⟩ := hs (p-F (if t=0 then 0 else u),q-G (if s=0 then 0 else v))
  have hf : F x=p-F (if t=0 then 0 else u) := congrArg Prod.fst hx
  have hg : G x=q-G (if s=0 then 0 else v) := congrArg Prod.snd hx
  refine ⟨(x,(s,t)),?_⟩
  rw [hM,map_add,map_add,hf,hg,sub_add_cancel,sub_add_cancel]

/-- The codimension-two chart is excluded if its exceptional cubic
slice is the sum of two products with disjoint factor spans. -/
theorem disjoint_exception_impossible (f₀ : Word → Int)
    (h0 : f₀ FlatRemoval.origin=6) (hpos : ∀ x∈labels, 0≤walsh f₀ x)
    (hpar : ∀ x∈labels, f₀ x%2=w x%2)
    (b₀ : V) (L : W×(Bit×Bit) ≃+ V) (he : ∀ u : W, u+u=0)
    (q : W×(Bit×Bit) → Bit) (hzero : ∀ x, q (x,0)=0)
    (a b c d e f a' b' c' d' e' f' : W →+ Bit)
    (A B C D E F A' B' C' D' E' F' : Bit)
    (hF : Function.Surjective (coords a b c)) (hG : Function.Surjective (coords d e f))
    (hs : Function.Surjective ((coords a' b' c').prod (coords d' e' f')))
    (hA : ∀ x, q (x,(1,0))=(A+a x)*(B+b x)*(C+c x))
    (hB : ∀ x, q (x,(0,1))=(D+d x)*(E+e x)*(F+f x))
    (hC : ∀ x, q (x,(1,1))=(A'+a' x)*(B'+b' x)*(C'+c' x)+
      (D'+d' x)*(E'+e' x)*(F'+f' x))
    (hdeg : Zaremsky.CubicSlices.degree 4 q)
    (hmask : ∀ x, q x=((walsh f₀ (encode (b₀+L x)).val/32 : Int):Bit)) : False := by
  classical
  obtain ⟨hj,u,v,hform⟩ := interpolate q hzero a b c d e f a' b' c' d' e' f'
    A B C D E F A' B' C' D' E' F' hF hG hs hA hB hC hdeg
  obtain ⟨M,hM,hproj⟩ := selector_surj (coords a b c) (coords d e f) hj u v (he u) (he v)
  let N := M.comp L.symm.toAddMonoidHom
  let target : Eight := ((1,(1-A,1-B,1-C)),(1,(1-D,1-E,1-F)))
  have hN : Function.Surjective N := hM.comp L.symm.surjective
  obtain ⟨β,hβ⟩ := hN (N b₀+target)
  apply fiber_exclusion f₀ h0 hpos hpar N hN β
  intro x hx
  obtain ⟨⟨y,s,t⟩,hy⟩ := L.surjective (x-b₀)
  have hxy : x=b₀+L (y,(s,t)) := by rw [hy,add_comm,sub_add_cancel]
  have hNx : N x=N b₀+M (y,(s,t)) := by
    rw [hxy,map_add]
    change N b₀+M (L.symm (L (y,(s,t)))) = _
    rw [L.symm_apply_apply]
  rw [hNx,hβ] at hx
  change ((N b₀).1+(M (y,(s,t))).1=(N b₀).1+target.1 ↔
    ¬ ((N b₀).2+(M (y,(s,t))).2=(N b₀).2+target.2)) at hx
  simp only [add_right_inj,hproj] at hx
  let Y := y+(if t=0 then 0 else u)
  let Z := y+(if s=0 then 0 else v)
  change ((s,(a Y,b Y,c Y))=(1,(1-A,1-B,1-C))) ↔
    ((t,(d Z,e Z,f Z))≠(1,(1-D,1-E,1-F))) at hx
  have hb (s a b c A B C : Bit) :
      s*((A+a)*(B+b)*(C+c))=1 ↔ (s,(a,b,c))=(1,(1-A,1-B,1-C)) := by
    revert s a b c A B C
    decide
  simp only [ne_eq,← hb s (a Y) (b Y) (c Y) A B C,← hb t (d Z) (e Z) (f Z) D E F] at hx
  have hbit (a b : Bit) : (a=1 ↔ b≠1) → a+b=1 := by revert a b; decide
  have H := (hform y s t).trans (hbit _ _ hx)
  rw [hmask,← hxy] at H
  exact (ZMod.intCast_eq_intCast_iff' _ 1 2).mp H

/-- A nonminimum quadratic-carrier exceptional slice forces a
larger zero flat, contradicting the maximal chart. -/
theorem quadratic_exception_impossible [Fintype W]
    (q : W×(Bit×Bit) → Bit) (hq : Zaremsky.CubicSlices.degree 4 q)
    (hz : ∀ x, q (x,0)=0) (hmax : CubicPlane.IsMaximalZero q)
    (hbin : ∀ x : W, x+x=0)
    (a b c d e f ℓ : W →+ Bit) (A B C D E F L : Bit)
    (hA : Function.Surjective (coords a b c)) (hB : Function.Surjective (coords d e f))
    (h₁ : ∀ x, q (x,(1,0))=(A+a x)*(B+b x)*(C+c x))
    (h₂ : ∀ x, q (x,(0,1))=(D+d x)*(E+e x)*(F+f x))
    (Q : W → Bit) (P : RankTwoPolar.Form W)
    (hP : ∀ x y, P y x=Q (x+y)+Q x+Q y+Q 0)
    (hAlt : ∀ x, P x x=0)
    (hℓ : ℓ≠0) (hr : 4<(QuadraticDivisors.restrictPolar P ℓ).ker.index)
    (h₃ : ∀ x, q (x,(1,1))=(L+ℓ x)*Q x) : False := by
  classical
  let s : Bit×Bit := (1,0)
  let t : Bit×Bit := (0,1)
  let u : Bit×Bit := (1,1)
  have H (x y z : W) : volume a b c x y z+volume d e f x y z =
      QuadraticDivisors.productForm ℓ P x y z := by
    have h := QuarticSlices.top_add q hq hz s t x y z
    rw [show s+t=u by decide,funext h₁,funext h₂,funext h₃] at h
    simpa only [leading_product,leading_linear_quadratic Q P hP,QuadraticDivisors.productForm] using h.symm
  obtain ⟨hk₁,hk₂⟩ := quadratic_exception_shared a b c d e f ℓ P hAlt hℓ hr hA hB H
  obtain ⟨x₁,hx₁⟩ := product_coset a b c A B C hA
  obtain ⟨x₂,hx₂⟩ := product_coset d e f D E F hB
  let γ (y : Bit×Bit) : Bit := if y=s then ℓ x₁ else if y=t then ℓ x₂ else 1-L
  have he (y : Bit×Bit) (hy : y≠0) (x : W) (hx : q (x,y)=1) : ℓ x=γ y := by
    have hCases : ∀ y : Bit×Bit, y=0 ∨ y=s ∨ y=t ∨ y=u := by decide
    rcases (hCases y).resolve_left hy with h|h|h
    · rw [h,h₁] at hx
      have H := hk₁ _ ((hx₁ x).mp hx)
      rw [map_sub,sub_eq_zero] at H
      simpa only [γ,h,ite_eq_left rfl,↓reduceIte] using H
    · rw [h,h₂] at hx
      have H := hk₂ _ ((hx₂ x).mp hx)
      rw [map_sub,sub_eq_zero] at H
      simpa only [γ,h,ite_eq_right (show t≠s by decide),ite_eq_left rfl,↓reduceIte] using H
    · rw [h,h₃] at hx
      have bit (a b c : Bit) : (a+b)*c=1 → b=1-a := by revert a b c; decide
      simpa only [γ,h,ite_eq_right (show u≠s by decide),ite_eq_right (show u≠t by decide)] using bit _ _ _ hx
  obtain ⟨v,hv⟩ : ∃ v, ℓ v=1 := by
    by_contra! hh
    apply hℓ
    apply AddMonoidHom.ext
    intro x
    have hbit (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    exact (hbit _).resolve_right (hh x)
  obtain ⟨β,R,hR,hZ⟩ := SliceEnlarge.enlarge q hz ℓ v hv (hbin v) γ he
  have hbound := CubicPlane.maximal_bound hmax R hR β hZ
  have hsur : Function.Surjective ℓ := by
    intro m
    have hbit (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    rcases hbit m with rfl|rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨v,hv⟩
  have hi : ℓ.ker.index=2 := by
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hsur,
      AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]
  have hc := ℓ.ker.card_mul_index
  rw [hi] at hc
  have hs : Nat.card (Bit×Bit)=4 := by rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]
  rw [Nat.card_prod,hs] at hbound
  have hp : 0<Nat.card W := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  omega

#print axioms interpolate
#print axioms fiber_exclusion
#print axioms selector_surj
#print axioms disjoint_exception_impossible
#print axioms quadratic_exception_impossible
end
end Zaremsky.QuarticTwoFlats
