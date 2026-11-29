import ZaremskyCubicUniqueness
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Zaremsky.CubicDivisors
open Zaremsky.AffineBaseline Zaremsky.CubicLeading Zaremsky.CubicContractions
open Zaremsky.CubicRestriction Zaremsky.CubicUniqueness

variable {W : Type*} [AddCommGroup W]

private theorem joint_range_small (F G : W →+ Trip) (ℓ : W →+ Bit)
    (h : ∀ x, ℓ x=0 → F x=0 → G x=0) :
    Nat.card (F.prod G).range≤16 := by
  classical
  let M := F.prod G
  have he (p : M.range) : ∃ x : W, M x=p.val := p.property
  choose lift hl using he
  let e (p : M.range) : Trip×Bit := (F (lift p),ℓ (lift p))
  have hi : Function.Injective e := by
    intro p q hp
    have hF : F (lift p)=F (lift q) := congrArg Prod.fst hp
    have hℓ : ℓ (lift p)=ℓ (lift q) := congrArg Prod.snd hp
    have hG := h (lift p-lift q) (by rw [map_sub,hℓ,sub_self])
      (by rw [map_sub,hF,sub_self])
    rw [map_sub,sub_eq_zero] at hG
    apply Subtype.ext
    rw [← hl p,← hl q]
    exact Prod.ext hF hG
  have hc : Nat.card (Trip×Bit)=16 := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_prod,ZMod.card]
  exact (Nat.card_le_card_of_injective e hi).trans_eq hc

/-- For triples whose collective span has rank at least five,
a hyperplane kills their sum only by killing each determinant.
This replaces an exterior-algebra divisor calculation. -/
theorem both_killed (a b c d e f ℓ : W →+ Bit)
    (hℓ : ℓ≠0)
    (ha : Function.Surjective (coords a b c))
    (hb : Function.Surjective (coords d e f))
    (hlarge : 16<Nat.card ((coords a b c).prod (coords d e f)).range) :
    (∀ x y z : ℓ.ker, volume a b c x.val y.val z.val + volume d e f x.val y.val z.val=0) ↔
      (∀ x∈(coords a b c).ker, ℓ x=0) ∧ (∀ x∈(coords d e f).ker, ℓ x=0) := by
  classical
  have H₁ := restriction_zero_iff a b c ℓ hℓ ha
  have H₂ := restriction_zero_iff d e f ℓ hℓ hb
  constructor
  · intro hSum
    have heq (x y z : ℓ.ker) : volume a b c x.val y.val z.val=volume d e f x.val y.val z.val := by
      have bit (a b : Bit) : a+b=0 → a=b := by revert a b; decide
      exact bit _ _ (hSum x y z)
    have hz : ∀ x y z : ℓ.ker, volume a b c x.val y.val z.val=0 := by
      by_contra! h
      obtain ⟨x,y,z,h⟩ := h
      have hA : Function.Surjective (coords (restrict a ℓ) (restrict b ℓ) (restrict c ℓ)) :=
        surj_of_nonzero _ _ _ x y z h
      have hB : Function.Surjective (coords (restrict d ℓ) (restrict e ℓ) (restrict f ℓ)) :=
        surj_of_nonzero _ _ _ x y z (fun h' => h ((heq x y z).trans h'))
      have hsmall := joint_range_small (coords a b c) (coords d e f) ℓ (by
        intro t ht hFt
        let v : ℓ.ker := ⟨t,ht⟩
        have ha' : a t=0 := congrArg Prod.fst hFt
        have hb' : b t=0 := congrArg (fun u : Trip => u.2.1) hFt
        have hc' : c t=0 := congrArg (fun u : Trip => u.2.2) hFt
        have hzero : ∀ y z : ℓ.ker, volume (restrict d ℓ) (restrict e ℓ) (restrict f ℓ) v y z=0 := by
          intro y z
          change volume d e f t y.val z.val=0
          rw [← heq v y z]
          change volume a b c t y.val z.val=0
          simp [volume,ha',hb',hc']
        have he := (volume_radical _ _ _ hB v).mp hzero
        exact Prod.ext he.1 (Prod.ext he.2.1 he.2.2))
      omega
    exact ⟨H₁.mp hz,H₂.mp (fun x y z => (heq x y z).symm.trans (hz x y z))⟩
  · intro ⟨h₁,h₂⟩ x y z
    rw [H₁.mpr h₁ x y z,H₂.mpr h₂ x y z,add_zero]

/-- A nonzero linear functional vanishing on a proper joint image.
When both projections are onto, it gives a nonzero shared factor. -/
theorem joint_not_surj_shared (F G : W →+ Trip)
    (hF : Function.Surjective F) (hG : Function.Surjective G)
    (h : ¬ Function.Surjective (F.prod G)) :
    ∃ ℓ : W →+ Bit, ℓ≠0 ∧ (∀ x∈F.ker, ℓ x=0) ∧ (∀ x∈G.ker, ℓ x=0) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let M := F.prod G
  let R : Submodule Bit Six := CubicCoordinates.linearize M.range
  have hR : R≠⊤ := by
    intro he
    apply h
    intro v
    have hv : v∈R := by rw [he]; trivial
    exact hv
  obtain ⟨φ,hφ,hker⟩ := R.exists_dual_map_eq_bot_of_lt_top hR.lt_top inferInstance
  let α : Trip →+ Bit := φ.toAddMonoidHom.comp (AddMonoidHom.inl Trip Trip)
  let β : Trip →+ Bit := φ.toAddMonoidHom.comp (AddMonoidHom.inr Trip Trip)
  have hAB (x y : Trip) : φ (x,y)=α x+β y := by
    change φ (x,y)=φ (x,0)+φ (0,y)
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using φ.map_add (x,0) (0,y)
  have hrel (x : W) : α (F x)+β (G x)=0 := by
    rw [← hAB]
    have hx : (F x,G x)∈R := ⟨x,rfl⟩
    have he : φ (F x,G x) ∈ R.map φ := ⟨_,hx,rfl⟩
    rwa [hker,Submodule.mem_bot] at he
  have hrel' (x : W) : α (F x)=β (G x) := by
    have he (x y : Bit) : x+y=0 → x=y := by revert x y; decide
    exact he _ _ (hrel x)
  let ℓ := α.comp F
  have hne : ℓ≠0 := by
    intro hzero
    have hFam (x : W) : α (F x)=0 := by
      change ℓ x=0
      rw [hzero,AddMonoidHom.zero_apply]
    have hα (x : Trip) : α x=0 := by obtain ⟨y,rfl⟩ := hF x; exact hFam y
    have hβ (x : Trip) : β x=0 := by
      obtain ⟨y,rfl⟩ := hG x
      exact (hrel' y).symm.trans (hFam y)
    apply hφ
    apply LinearMap.ext
    intro x
    change φ x=0
    obtain ⟨u,v⟩ := x
    rw [hAB,hα,hβ,add_zero]
  refine ⟨ℓ,hne,?_,?_⟩
  · intro x hx
    change α (F x)=0
    rw [show F x=0 from hx,map_zero]
  · intro x hx
    change α (F x)=0
    rw [hrel',show G x=0 from hx,map_zero]

/-- Three nonzero determinant forms that add as F+G=H share a
nonzero divisor direction. Disjoint factor spaces are impossible
because the contraction would have index sixteen rather than four. -/
theorem triple_shared (a b c d e f i j k : W →+ Bit)
    (hF : Function.Surjective (coords a b c))
    (hG : Function.Surjective (coords d e f))
    (hH : Function.Surjective (coords i j k))
    (h : ∀ x y z, volume a b c x y z + volume d e f x y z = volume i j k x y z) :
    ∃ ℓ : W →+ Bit, ℓ≠0 ∧ (∀ x∈(coords a b c).ker, ℓ x=0) ∧
      (∀ x∈(coords d e f).ker, ℓ x=0) ∧ (∀ x∈(coords i j k).ker, ℓ x=0) := by
  classical
  let F := coords a b c
  let G := coords d e f
  let H := coords i j k
  have hn : ¬ Function.Surjective (F.prod G) := by
    intro hs
    obtain ⟨x,hx⟩ := hs ((1,0,0),(1,0,0))
    have hfx : F x=(1,0,0) := congrArg Prod.fst hx
    have hgx : G x=(1,0,0) := congrArg Prod.snd hx
    obtain ⟨R,hR,hRi⟩ := contraction_index F G hs x
    obtain ⟨S,hS,hSi⟩ := single_contraction_index H hH x
    have he : R=S := by
      ext y
      rw [hR,hS]
      simp only [F,G,H,← volume_cross,h]
    rw [hfx,hgx] at hRi
    have hn : ((1,0,0):Trip)≠0 := by decide
    simp only [hn,false_and,ite_false,or_self] at hRi
    rw [← he,hRi] at hSi
    omega
  obtain ⟨ℓ,hℓ,h₁,h₂⟩ := joint_not_surj_shared F G hF hG hn
  refine ⟨ℓ,hℓ,h₁,h₂,(restriction_zero_iff i j k ℓ hℓ hH).mp ?_⟩
  intro x y z
  rw [← h,(restriction_zero_iff a b c ℓ hℓ hF).mpr h₁ x y z,
    (restriction_zero_iff d e f ℓ hℓ hG).mpr h₂ x y z,add_zero]

#print axioms both_killed
#print axioms joint_not_surj_shared
#print axioms triple_shared
end Zaremsky.CubicDivisors
