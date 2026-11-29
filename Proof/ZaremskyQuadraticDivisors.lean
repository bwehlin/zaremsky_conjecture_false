import ZaremskyQuarticCoordinates

namespace Zaremsky.QuadraticDivisors
open Zaremsky.AffineBaseline Zaremsky.CubicLeading

variable {W : Type*} [AddCommGroup W]

private theorem neq_char_one (a : W →+ Bit) (ha : a≠0) : ∃ x, a x=1 := by
  classical
  by_contra! h
  apply ha
  apply AddMonoidHom.ext
  intro x
  have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  exact (hb _).resolve_right (h x)

private theorem independent (a ℓ : W →+ Bit) (hℓ : ℓ≠0) (ha : a≠0) (hne : a≠ℓ) :
    ∃ x : ℓ.ker, a x.val=1 := by
  classical
  by_contra! h
  have hb (v : Bit) : v=0 ∨ v=1 := by revert v; decide
  have hK (x : W) (hx : ℓ x=0) : a x=0 :=
    (hb _).resolve_right (h ⟨x,hx⟩)
  obtain ⟨v,hv⟩ := neq_char_one ℓ hℓ
  have H (x : W) : a x = ℓ x*a v := by
    rcases hb (ℓ x) with h0 | h1
    · rw [hK x h0,h0,zero_mul]
    · have he := hK (x-v) (by rw [map_sub,h1,hv,sub_self])
      rw [map_sub,sub_eq_zero] at he
      rwa [h1,one_mul]
  rcases hb (a v) with h0 | h1
  · apply ha
    ext x
    rw [H x,h0,mul_zero]
    rfl
  · apply hne
    ext x
    rw [H x,h1,mul_one]

/-- An alternating bilinear form vanishing on a hyperplane has rank
at most two, proved by two scalar coordinates rather than matrices. -/
theorem index_le_four_of_hyperplane [Finite W] (B : RankTwoPolar.Form W)
    (hAlt : ∀ x, B x x=0) (ℓ : W →+ Bit)
    (hZ : ∀ x y, ℓ x=0 → ℓ y=0 → B x y=0) :
    B.ker.index≤4 := by
  classical
  by_cases h : ℓ=0
  · have he : B=0 := by
      apply AddMonoidHom.ext
      intro x
      apply AddMonoidHom.ext
      intro y
      apply hZ <;> rw [h,AddMonoidHom.zero_apply]
    rw [he,AddMonoidHom.ker_zero,AddSubgroup.index_top]
    decide
  · obtain ⟨v,hv⟩ := neq_char_one ℓ h
    let A := ℓ.prod (B v)
    have hsub : A.ker≤B.ker := by
      intro x hx
      have hx₁ : ℓ x=0 := congrArg Prod.fst (show A x=0 from hx)
      have hx₂ : B v x=0 := congrArg Prod.snd (show A x=0 from hx)
      change B x=0
      apply AddMonoidHom.ext
      intro y
      change B x y=0
      have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
      rcases hb (ℓ y) with h0 | h1
      · exact hZ x y hx₁ h0
      · have he := hZ x (y-v) hx₁ (by rw [map_sub,h1,hv,sub_self])
        rw [map_sub,sub_eq_zero,RankTwoPolar.symmetry B hAlt x v,hx₂] at he
        exact he
    have hd := AddSubgroup.index_dvd_of_le hsub
    have hA : A.ker.index≤4 := by
      rw [AddSubgroup.index_ker]
      have h := Nat.card_le_card_of_injective
        (fun b : A.range => b.val) Subtype.val_injective
      have he : Nat.card (Bit×Bit)=4 := by rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]
      exact h.trans_eq he
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite) hd).trans hA

def restrictPolar (B : RankTwoPolar.Form W) (a : W →+ Bit) : RankTwoPolar.Form a.ker :=
  { toFun := fun x => (B x.val).comp a.ker.subtype
    map_zero' := by ext y; simp
    map_add' := by intro x y; ext z; simp }

def productForm (a : W →+ Bit) (B : RankTwoPolar.Form W) (x y z : W) : Bit :=
  a x*B z y + a y*B z x + a z*B y x

/-- If the quadratic on the carrier has rank at least four, the
carrier selector is the only nonzero divisor of its cubic top form. -/
theorem selector_unique [Finite W] (B : RankTwoPolar.Form W)
    (hB : ∀ v, B v v=0) (a ℓ : W →+ Bit) (ha : a≠0) (hℓ : ℓ≠0)
    (hr : 4<(restrictPolar B a).ker.index)
    (hz : ∀ x y z : ℓ.ker, productForm a B x.val y.val z.val=0) :
    a=ℓ := by
  classical
  by_contra hn
  obtain ⟨v,hv⟩ := independent a ℓ hℓ ha hn
  let L : a.ker →+ Bit := ℓ.comp a.ker.subtype
  have he : ∀ x y : a.ker, L x=0 → L y=0 → restrictPolar B a x y=0 := by
    intro x y hx hy
    have hx' : a x.val=0 := x.property
    have hy' : a y.val=0 := y.property
    have h := hz v ⟨y.val,hy⟩ ⟨x.val,hx⟩
    change a v.val*B x.val y.val+a y.val*B x.val v.val+a x.val*B y.val v.val=0 at h
    simp only [hv,hx',hy',zero_mul,one_mul,add_zero] at h
    exact h
  have H := index_le_four_of_hyperplane (restrictPolar B a)
    (fun x => hB x.val) L he
  omega

#print axioms selector_unique
end Zaremsky.QuadraticDivisors
