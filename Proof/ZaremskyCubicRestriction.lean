import ZaremskyCubicContractions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Zaremsky.CubicRestriction
open scoped Matrix BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicLeading Zaremsky.CubicContractions

variable {W : Type*} [AddCommGroup W]

/-- A nonzero determinant supplies an onto triple of coordinates,
without a choice of basis of the ambient vector space. -/
theorem surj_of_nonzero (a b c : W →+ Bit) (x y z : W)
    (h : volume a b c x y z ≠ 0) :
    Function.Surjective (coords a b c) := by
  let M : Matrix (Fin 3) (Fin 3) Bit := !![a x,a y,a z; b x,b y,b z; c x,c y,c z]
  have hdet : M.det = volume a b c x y z := by
    rw [Matrix.det_fin_three]
    have hn (r : Bit) : -r=r := by revert r; decide
    change a x*b y*c z-a x*b z*c y-a y*b x*c z+a y*b z*c x+a z*b x*c y-a z*b y*c x = _
    simp only [sub_eq_add_neg,hn,volume]
  have hu : IsUnit M.det := by
    rw [hdet]
    have he (v : Bit) (hv : v ≠ 0) : v=1 := by revert v; decide
    rw [he _ h]
    exact isUnit_one
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det M).mpr hu)
  rintro ⟨p,q,r⟩
  obtain ⟨v,hv⟩ := hs ![p,q,r]
  let sel (t : Bit) (w : W) : W := if t=0 then 0 else w
  have hsel (f : W →+ Bit) (t : Bit) (w : W) : f (sel t w) = f w*t := by
    have hb (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    rcases hb t with rfl|rfl <;> simp [sel,show (1:Bit)≠0 by decide]
  refine ⟨sel (v 0) x + sel (v 1) y + sel (v 2) z,?_⟩
  apply Prod.ext
  · have h := congrFun hv 0
    change (a (sel (v 0) x + sel (v 1) y + sel (v 2) z))=p
    simpa [map_add,hsel,Matrix.mulVec,dotProduct,Fin.sum_univ_three,M] using h
  · apply Prod.ext
    · have h := congrFun hv 1
      change (b (sel (v 0) x + sel (v 1) y + sel (v 2) z))=q
      simpa [map_add,hsel,Matrix.mulVec,dotProduct,Fin.sum_univ_three,M] using h
    · have h := congrFun hv 2
      change (c (sel (v 0) x + sel (v 1) y + sel (v 2) z))=r
      simpa [map_add,hsel,Matrix.mulVec,dotProduct,Fin.sum_univ_three,M] using h

theorem volume_zero_iff (a b c : W →+ Bit) :
    (∀ x y z, volume a b c x y z=0) ↔ ¬ Function.Surjective (coords a b c) := by
  classical
  constructor
  · intro h hs
    obtain ⟨x,hx⟩ := hs (1,0,0)
    obtain ⟨y,hy⟩ := hs (0,1,0)
    obtain ⟨z,hz⟩ := hs (0,0,1)
    have he := h x y z
    rw [volume_cross,hx,hy,hz] at he
    exact (by decide : CubicContractions.dot (cross (1,0,0) (0,1,0)) (0,0,1) ≠ 0) he
  · intro h x y z
    by_contra! he
    exact h (surj_of_nonzero _ _ _ _ _ _ he)

def restrict (a ℓ : W →+ Bit) : ℓ.ker →+ Bit := a.comp ℓ.ker.subtype

/-- A divisor direction for a single determinant is exactly a
functional annihilating its original radical. -/
theorem restriction_zero_iff (a b c ℓ : W →+ Bit) (hℓ : ℓ ≠ 0)
    (hs : Function.Surjective (coords a b c)) :
    (∀ x y z : ℓ.ker, volume a b c x.val y.val z.val=0) ↔
      ∀ w ∈ (coords a b c).ker, ℓ w=0 := by
  have H := volume_zero_iff (restrict a ℓ) (restrict b ℓ) (restrict c ℓ)
  change (∀ x y z : ℓ.ker, volume a b c x.val y.val z.val=0) ↔ _ at H ⊢
  rw [H]
  let M := coords a b c
  let R := coords (restrict a ℓ) (restrict b ℓ) (restrict c ℓ)
  change (¬ Function.Surjective R) ↔ _
  constructor
  · intro hn w hw
    by_contra! hW
    have hbit (t : Bit) : t=0 ∨ t=1 := by revert t; decide
    have hw' := (hbit (ℓ w)).resolve_left hW
    apply hn
    intro y
    obtain ⟨v,hv⟩ := hs y
    have hMw : M w=0 := hw
    rcases hbit (ℓ v) with h0|h1
    · exact ⟨⟨v,h0⟩,hv⟩
    · have h : ℓ (v+w)=0 := by rw [map_add,h1,hw']; decide
      refine ⟨⟨v+w,h⟩,?_⟩
      change M (v+w)=y
      rw [map_add,hMw,add_zero]; exact hv
  · intro ha hr
    obtain ⟨w,hw⟩ : ∃ w, ℓ w ≠ 0 := by
      by_contra! h
      exact hℓ (AddMonoidHom.ext h)
    obtain ⟨v,hv⟩ := hr (M w)
    change M v.val = M w at hv
    have h : w-v.val ∈ M.ker := by
      change M (w-v.val)=0
      rw [map_sub,hv,sub_self]
    have hz := ha _ h
    have hv0 : ℓ v.val=0 := v.property
    rw [map_sub,hv0,sub_zero] at hz
    exact hw hz

#print axioms surj_of_nonzero
#print axioms restriction_zero_iff
end Zaremsky.CubicRestriction
