import ZaremskyQuinticSelectors

namespace Zaremsky.AffineSection
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.CubicNormalForm
open Zaremsky.QuadraticWeight Zaremsky.TopDerivatives

variable {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]

theorem surjective_bit {T : Type*} [AddCommGroup T] (ℓ : T →+ Bit) (hl : ℓ≠0) :
    Function.Surjective ℓ := by
  have hcases : ∀ t : Bit, t=0 ∨ t=1 := by decide
  intro z
  rcases hcases z with rfl|rfl
  · exact ⟨0,map_zero _⟩
  · by_contra! h
    apply hl
    ext x
    exact (hcases _).resolve_right (h x)


/-- A support hyperplane removes one degree by moving its empty
parallel slice to zero and differentiating in the transverse direction. -/
theorem section_form (n : Nat) (f : T → Bit) (hf : degree (n+1) f)
    (ℓ : T →+ Bit) (a : Bit) (hl : ℓ≠0) (hs : ∀ x,f x=1 → ℓ x=a) :
    ∃ (E : ℓ.ker×Bit ≃+ T) (b : T) (q : ℓ.ker → Bit),
      degree n q ∧ (∀ x s, f (b+E (x,s))=s*q x) ∧
      @weight _ (Fintype.ofFinite _) q=weight f := by
  classical
  letI : Fintype ℓ.ker := Fintype.ofFinite _
  have hh := surjective_bit ℓ hl
  obtain ⟨v,hv⟩ := hh 1
  obtain ⟨b,hb⟩ := hh (a+1)
  let S := CubicPlane.onBit v (binary_add_self v)
  have hS (s : Bit) : ℓ (S s)=s := by
    have ht : ∀ s : Bit,s=0 ∨ s=1 := by decide
    rcases ht s with rfl|rfl
    · exact (congrArg ℓ (map_zero S)).trans (map_zero ℓ)
    · exact hv
  let M : ℓ.ker×Bit →+ T := ℓ.ker.subtype.coprod S
  have hM (x : ℓ.ker×Bit) : ℓ (M x)=x.2 := by
    change ℓ (x.1.val+S x.2)=x.2
    rw [map_add,show ℓ x.1.val=0 from x.1.property,hS,zero_add]
  have hinj : Function.Injective M := by
    rintro ⟨x,s⟩ ⟨y,t⟩ he
    have hst : s=t := (hM (x,s)).symm.trans ((congrArg ℓ he).trans (hM (y,t)))
    subst t
    have h : x.val+S s=y.val+S s := he
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have hsurj : Function.Surjective M := by
    intro x
    let k : ℓ.ker := ⟨x-S (ℓ x),by change ℓ (x-S (ℓ x))=0; rw [map_sub,hS,sub_self]⟩
    exact ⟨(k,ℓ x),sub_add_cancel _ _⟩
  let E : ℓ.ker×Bit ≃+ T := AddEquiv.ofBijective M ⟨hinj,hsurj⟩
  let g (p : ℓ.ker×Bit) := f (b+E p)
  let q (x : ℓ.ker) := g (x,1)
  have hz (x : ℓ.ker) : g (x,0)=0 := by
    have ht : ∀ s : Bit,s=0 ∨ s=1 := by decide
    refine (ht _).resolve_right (fun h => ?_)
    have H := hs _ h
    change ℓ (b+M (x,0))=a at H
    rw [map_add,hM,hb,add_zero] at H
    exact (by decide : ∀ a : Bit, a+1≠a) a H
  have hd : degree (n+1) g := degree_affine_pull _ hf E.toAddMonoidHom b
  have hq : degree n q := by
    have H := slice_degree_drop n hd (AddMonoidHom.inl ℓ.ker Bit) 0
      (fun x => by simpa using hz x) (0,1)
    simpa using H
  have htab (x : ℓ.ker) (s : Bit) : g (x,s)=s*q x := by
    have ht : ∀ s : Bit,s=0 ∨ s=1 := by decide
    rcases ht s with rfl|rfl
    · simpa only [zero_mul] using hz x
    · simp only [one_mul,q]
  have hw : weight g=weight f := CubicCoordinates.weight_congr f (E.toEquiv.trans (Equiv.addLeft b))
  have ht (s : Bit) : weight (fun x : ℓ.ker => g (x,s))=if s=1 then weight q else 0 := by
    simp only [htab]
    have h : ∀ s : Bit,s=0 ∨ s=1 := by decide
    rcases h s with rfl|rfl <;> simp [weight,show (0:Bit)≠1 by decide]
  have hwq : weight q=weight f := by
    rw [←hw,SliceSurplus.weight_sum]
    simp [ht]
  exact ⟨E,b,q,hq,htab,hwq⟩

omit [Module Bit T] in
theorem ker_half (ℓ : T →+ Bit) (h : ℓ≠0) : Nat.card ℓ.ker*2 = Fintype.card T := by
  have hh := ℓ.ker.card_mul_index
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr (surjective_bit ℓ h),
    AddSubgroup.card_top,Nat.card_eq_fintype_card (α:=Bit),ZMod.card,
    Nat.card_eq_fintype_card (α:=T)] at hh
  exact hh

#print axioms section_form
end Zaremsky.AffineSection
