import ZaremskyPureTop

namespace Zaremsky.VolumeRankOne
open Zaremsky.AffineBaseline Zaremsky.VolumeForms

def linear {T U : Type*} [AddCommGroup T] [Module Bit T] [AddCommGroup U] [Module Bit U]
    (F : T→+U) : T→ₗ[Bit]U where
  toFun := F
  map_add' := F.map_add
  map_smul' b x := by
    have h : ∀ b : Bit,b=0 ∨ b=1 := by decide
    rcases h b with rfl|rfl <;> simp

theorem volume_comp {T : Type*} [AddCommGroup T] {n : Nat} (A : T→+Cube n)
    (E : Cube n≃+Cube n) (v : Fin n→T) :
    volume (E.toAddMonoidHom.comp A) v=volume A v := by
  let D := LinearEquiv.ofBijective (linear E.toAddMonoidHom) E.bijective
  change (Pi.basisFun Bit (Fin n)).det ((linear E.toAddMonoidHom) ∘ (A ∘ v))=_
  rw [Module.Basis.det_comp]
  have h := LinearEquiv.isUnit_det' D
  change IsUnit (LinearMap.det (linear E.toAddMonoidHom)) at h
  have hh := (isUnit_iff_ne_zero.mp h)
  have he : LinearMap.det (linear E.toAddMonoidHom)=1 :=
    ((by decide : ∀ b : Bit,b=0 ∨ b=1) _).resolve_left hh
  rw [he,one_mul]
  rfl

private theorem send_to_basis {n : Nat} (x : Cube n) (hx : x≠0) :
    ∃ (E : Cube n≃+Cube n) (j : Fin n), E x=Pi.single j 1 := by
  classical
  have h := (linearIndepOn_singleton_iff (R := Bit) (v := (id : Cube n → Cube n)) (i := x)).mpr hx
  let I := h.extend (Set.subset_univ _)
  letI : Fintype I := Fintype.ofFinite _
  let B := Module.Basis.extend h
  have hc : Fintype.card I=n := by
    rw [←Module.finrank_eq_card_basis B,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hc
  let i : I := ⟨x,Module.Basis.subset_extend h (by simp)⟩
  let V := B.repr.trans (Finsupp.domLCongr (R:=Bit) e) |>.trans (Finsupp.linearEquivFunOnFinite Bit Bit (Fin n))
  refine ⟨V.toAddEquiv,e i,?_⟩
  have hi : B i=x := Module.Basis.extend_apply_self h i
  calc
    _ = V (B i) := congrArg V hi.symm
    _ = _ := by
      change Finsupp.linearEquivFunOnFinite Bit Bit (Fin n)
        (Finsupp.domLCongr (R:=Bit) e (B.repr (B i)))=_
      rw [Module.Basis.repr_self,Finsupp.domLCongr_single,Finsupp.linearEquivFunOnFinite_single]

private theorem factor_automorphism {W : Type*} [AddCommGroup W] {n : Nat}
    (A B : W→+Cube n) (hA : Function.Surjective A) (hB : Function.Surjective B)
    (hK : A.ker=B.ker) :
    ∃ E : Cube n≃+Cube n, ∀ x,E (A x)=B x := by
  let F := A.liftOfSurjective hA ⟨B,hK.le⟩
  have hF (x : W) : F (A x)=B x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ x
  have hi : Function.Injective F := by
    intro u v he
    obtain ⟨x,rfl⟩ := hA u
    obtain ⟨y,rfl⟩ := hA v
    rw [hF,hF] at he
    have h : x-y∈B.ker := by change B (x-y)=0; rw [map_sub,he,sub_self]
    rw [←hK] at h
    change A (x-y)=0 at h
    rwa [map_sub,sub_eq_zero] at h
  have hs : Function.Surjective F := fun v => by
    obtain ⟨x,hx⟩ := hB v
    exact ⟨A x,(hF x).trans hx⟩
  exact ⟨AddEquiv.ofBijective F ⟨hi,hs⟩,hF⟩

private def bitVector {n : Nat} (z : Cube n) : Bit→+Cube n where
  toFun s := s • z
  map_zero' := zero_smul _ _
  map_add' s t := add_smul s t z

/-- Two leading determinants with equal, onto restrictions to a
hyperplane have a sum which is zero or a single determinant. -/
theorem sum_is_pure {T : Type*} [AddCommGroup T] {n : Nat}
    (A B : T→+Cube n) (ℓ : T→+Bit) (hℓ : ℓ≠0)
    (hA : Function.Surjective (A.comp ℓ.ker.subtype))
    (hB : Function.Surjective (B.comp ℓ.ker.subtype))
    (he : ∀ v,volume (A.comp ℓ.ker.subtype) v=volume (B.comp ℓ.ker.subtype) v) :
    (∀ v,volume A v+volume B v=0) ∨
      ∃ L : T→+Cube n, Function.Surjective L ∧ ∀ v,volume A v+volume B v=volume L v := by
  classical
  let a := A.comp ℓ.ker.subtype
  let b := B.comp ℓ.ker.subtype
  have hK : b.ker=a.ker := by
    ext x
    change b x=0 ↔ a x=0
    rw [←volume_radical b hB x,←volume_radical a hA x]
    have h (v : Fin n→ℓ.ker) : volume b v=volume a v := (he v).symm
    simp only [h]
  obtain ⟨E,hE⟩ := factor_automorphism b a hB hA hK
  let B' := E.toAddMonoidHom.comp B
  have hAB (x : T) (hx : ℓ x=0) : B' x=A x := hE ⟨x,hx⟩
  obtain ⟨y,hy⟩ := AffineSection.surjective_bit ℓ hℓ 1
  let z := B' y-A y
  have hDiff (x : T) : B' x=A x+ℓ x • z := by
    have hbit : ∀ t : Bit,t=0 ∨ t=1 := by decide
    rcases hbit (ℓ x) with h|h
    · simp [h,hAB x h]
    · have hh := hAB (x-y) (by rw [map_sub,h,hy,sub_self])
      rw [map_sub,map_sub] at hh
      rw [h,one_smul]
      dsimp [z]
      calc
        B' x = B' x - B' y + B' y := by abel
        _ = A x - A y + B' y := by rw [hh]
        _ = _ := by abel
  by_cases hz : z=0
  · left
    have hBA : B'=A := by ext x i; simp [hDiff,hz]
    intro v
    rw [←volume_comp B E v]
    change volume A v+volume B' v=0
    rw [hBA,CubicNormalForm.binary_add_self]
  · right
    obtain ⟨D,j,hD⟩ := send_to_basis z hz
    let F := D.toAddMonoidHom.comp A
    let G := D.toAddMonoidHom.comp B'
    have hFG (x : T) : G x=F x+ℓ x • (Pi.single j (1:Bit) : Cube n) := by
      change D (B' x)=D (A x)+_
      rw [hDiff,map_add]
      have hbit : ∀ t : Bit,t=0 ∨ t=1 := by decide
      rcases hbit (ℓ x) with h|h <;> simp [h,hD]
    let L : T→+Cube n := {
      toFun x i := if i=j then ℓ x else F x i
      map_zero' := by funext i; by_cases h : i=j <;> simp [h]
      map_add' := by intro x y; funext i; by_cases h : i=j <;> simp [h,Pi.add_apply] }
    have hF : Function.Surjective (F.comp ℓ.ker.subtype) := D.surjective.comp hA
    have hL : Function.Surjective L := by
      intro u
      obtain ⟨t,ht⟩ := AffineSection.surjective_bit ℓ hℓ (u j)
      obtain ⟨w,hw⟩ := hF (u-F t)
      refine ⟨w.val+t,?_⟩
      funext i
      have h₀ : F w.val=u-F t := hw
      change (if i=j then ℓ (w.val+t) else F (w.val+t) i)=u i
      rw [map_add,show ℓ w.val=0 from w.property,zero_add,ht,map_add,h₀,sub_add_cancel]
      by_cases hi : i=j <;> simp [hi]
    refine ⟨L,hL,?_⟩
    intro v
    have hA' : volume A v=volume F v := (volume_comp A D v).symm
    have hB' : volume B v=volume G v := ((volume_comp B E v).symm).trans (volume_comp B' D v).symm
    rw [hA',hB']
    let N : Matrix (Fin n) (Fin n) Bit := Matrix.of (F ∘ v)
    have he₁ : Matrix.of (G ∘ v)=N.updateCol j ((fun i => N i j)+(ℓ ∘ v)) := by
      ext i k
      change G (v i) k = _
      rw [hFG]
      by_cases hk : k=j
      · subst k
        simp [Matrix.updateCol,Pi.single_apply,N]
      · simp [Matrix.updateCol,Pi.single_apply,N,hk]
    have he₂ : Matrix.of (L ∘ v)=N.updateCol j (ℓ ∘ v) := by
      ext i k
      change (if k=j then ℓ (v i) else F (v i) k)=_
      by_cases hk : k=j <;> simp [Matrix.updateCol,N,hk]
    have he₃ : N.updateCol j (fun i => N i j)=N := by
      ext i k
      by_cases hk : k=j <;> simp [Matrix.updateCol,hk]
    simp only [volume,Pi.basisFun_det_apply]
    change N.det + (Matrix.of (G ∘ v)).det = (Matrix.of (L ∘ v)).det
    rw [he₁,he₂,Matrix.det_updateCol_add,he₃,←add_assoc,
      CubicNormalForm.binary_add_self,zero_add]

#print axioms sum_is_pure
end Zaremsky.VolumeRankOne
