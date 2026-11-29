import ZaremskyQuadraticDivisors

namespace Zaremsky.QuarticInterpolate
open Zaremsky.AffineBaseline Zaremsky.CubicLeading Zaremsky.CubicContractions
open Zaremsky.QuarticSlices Zaremsky.CubicUniqueness
variable {W : Type*} [AddCommGroup W]

/-- A triple product with independent coordinate map is precisely a
coset of its kernel; this describes its support without a basis. -/
theorem product_coset (a b c : W →+ Bit) (A B C : Bit)
    (hs : Function.Surjective (coords a b c)) :
    ∃ u : W, ∀ x, (A+a x)*(B+b x)*(C+c x)=1 ↔ x-u ∈ (coords a b c).ker := by
  obtain ⟨u,hu⟩ := hs (1-A,1-B,1-C)
  have ha : a u=1-A := congrArg Prod.fst hu
  have hb : b u=1-B := congrArg (fun v : Trip => v.2.1) hu
  have hc : c u=1-C := congrArg (fun v : Trip => v.2.2) hu
  refine ⟨u,fun x => ?_⟩
  change (A+a x)*(B+b x)*(C+c x)=1 ↔
    (a (x-u),b (x-u),c (x-u))=(0,0,0)
  rw [map_sub,map_sub,map_sub,ha,hb,hc]
  have he (a b c A B C : Bit) :
      (A+a)*(B+b)*(C+c)=1 ↔ (a-(1-A),b-(1-B),c-(1-C))=(0,0,0) := by
    revert a b c A B C
    decide
  exact he _ _ _ _ _ _

/-- If two triple products have the same factor kernel, they are
translates. The proof matches their affine coset centers. -/
theorem product_translate (a b c a' b' c' : W →+ Bit)
    (A B C A' B' C' : Bit) (hs : Function.Surjective (coords a b c))
    (hs' : Function.Surjective (coords a' b' c'))
    (hk : (coords a b c).ker=(coords a' b' c').ker) :
    ∃ u : W, ∀ x, (A'+a' x)*(B'+b' x)*(C'+c' x) =
      (A+a (x+u))*(B+b (x+u))*(C+c (x+u)) := by
  obtain ⟨s,hs₀⟩ := product_coset a b c A B C hs
  obtain ⟨t,ht₀⟩ := product_coset a' b' c' A' B' C' hs'
  refine ⟨s-t,fun x => ?_⟩
  have he (a b : Bit) : (a=1 ↔ b=1) → a=b := by revert a b; decide
  apply he
  rw [ht₀,hs₀,hk]
  rw [show x+(s-t)-s=x-t by abel]

theorem no_divisor_disjoint (a b c d e f ℓ : W →+ Bit)
    (hs : Function.Surjective ((coords a b c).prod (coords d e f))) (hℓ : ℓ≠0)
    (hz : ∀ x y z : ℓ.ker, volume a b c x.val y.val z.val+volume d e f x.val y.val z.val=0) :
    False := by
  let F := coords a b c
  let G := coords d e f
  have hF : Function.Surjective F := fun x => by
    obtain ⟨u,hu⟩ := hs (x,0)
    exact ⟨u,congrArg Prod.fst hu⟩
  have hG : Function.Surjective G := fun x => by
    obtain ⟨u,hu⟩ := hs (0,x)
    exact ⟨u,congrArg Prod.snd hu⟩
  have hc : Nat.card (F.prod G).range=64 := by
    rw [AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top,Nat.card_eq_fintype_card]
    simp [Fintype.card_prod,ZMod.card]
  change Nat.card ((coords a b c).prod (coords d e f)).range=64 at hc
  obtain ⟨hl₁,hl₂⟩ := (CubicDivisors.both_killed a b c d e f ℓ hℓ hF hG (by omega)).mp hz
  apply hℓ
  apply AddMonoidHom.ext
  intro x
  obtain ⟨v,hv⟩ := hs (F x,0)
  have hv₁ : F v=F x := congrArg Prod.fst hv
  have hv₂ : G v=0 := congrArg Prod.snd hv
  have hxv : x-v∈F.ker := by change F (x-v)=0; rw [map_sub,hv₁,sub_self]
  have h₁ := hl₁ _ hxv
  have h₂ := hl₂ _ hv₂
  rw [map_sub,h₂,sub_zero] at h₁
  exact h₁

/-- In the disjoint exceptional case the pure-slice factors are also
disjoint and their kernels match the exceptional factors up to swap. -/
theorem match_exception (a b c d e f a' b' c' d' e' f' : W →+ Bit)
    (hF : Function.Surjective (coords a b c)) (hG : Function.Surjective (coords d e f))
    (hs : Function.Surjective ((coords a' b' c').prod (coords d' e' f')))
    (h : ∀ x y z, volume a b c x y z+volume d e f x y z =
      volume a' b' c' x y z+volume d' e' f' x y z) :
    Function.Surjective ((coords a b c).prod (coords d e f)) ∧
      (((coords a b c).ker=(coords a' b' c').ker ∧ (coords d e f).ker=(coords d' e' f').ker) ∨
       ((coords a b c).ker=(coords d' e' f').ker ∧ (coords d e f).ker=(coords a' b' c').ker)) := by
  classical
  have he : Function.Surjective ((coords a b c).prod (coords d e f)) := by
    by_contra hn
    obtain ⟨ℓ,hℓ,h₁,h₂⟩ := CubicDivisors.joint_not_surj_shared _ _ hF hG hn
    apply no_divisor_disjoint a' b' c' d' e' f' ℓ hs hℓ
    intro x y z
    rw [← h,(CubicRestriction.restriction_zero_iff a b c ℓ hℓ hF).mpr h₁ x y z,
      (CubicRestriction.restriction_zero_iff d e f ℓ hℓ hG).mpr h₂ x y z,add_zero]
  refine ⟨he,recover_pair _ _ _ _ he hs ?_⟩
  funext x y z
  simpa only [pairForm,← volume_cross] using h x y z

/-- In the nonminimum quadratic-carrier case the selector of the
exceptional slice is a common divisor of the pure-slice products. -/
theorem quadratic_exception_shared [Finite W]
    (a b c d e f ℓ : W →+ Bit) (P : RankTwoPolar.Form W)
    (hAlt : ∀ x, P x x=0) (hℓ : ℓ≠0)
    (hr : 4<(QuadraticDivisors.restrictPolar P ℓ).ker.index)
    (hF : Function.Surjective (coords a b c)) (hG : Function.Surjective (coords d e f))
    (h : ∀ x y z, volume a b c x y z+volume d e f x y z =
      QuadraticDivisors.productForm ℓ P x y z) :
    (∀ x∈(coords a b c).ker, ℓ x=0) ∧ (∀ x∈(coords d e f).ker, ℓ x=0) := by
  classical
  have hn : ¬ Function.Surjective ((coords a b c).prod (coords d e f)) := by
    intro hs
    apply no_divisor_disjoint a b c d e f ℓ hs hℓ
    intro x y z
    rw [h]
    have hx : ℓ x.val=0 := x.property
    have hy : ℓ y.val=0 := y.property
    have hz : ℓ z.val=0 := z.property
    simp [QuadraticDivisors.productForm,hx,hy,hz]
  obtain ⟨L,hL,hA,hB⟩ := CubicDivisors.joint_not_surj_shared _ _ hF hG hn
  have H : ℓ=L := QuadraticDivisors.selector_unique P hAlt ℓ L hℓ hL hr (by
    intro x y z
    rw [← h,(CubicRestriction.restriction_zero_iff a b c L hL hF).mpr hA x y z,
      (CubicRestriction.restriction_zero_iff d e f L hL hG).mpr hB x y z,add_zero])
  rw [H]
  exact ⟨hA,hB⟩

#print axioms product_translate
#print axioms match_exception
#print axioms quadratic_exception_shared
end Zaremsky.QuarticInterpolate
