import ZaremskyLeadingForms
import ZaremskyQuarticWeightGap

namespace Zaremsky.VolumeForms
open scoped BigOperators Matrix
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.TopDerivatives Zaremsky.LeadingForms

variable {T : Type*} [AddCommGroup T]

abbrev Cube (n : Nat) := Fin n → Bit

noncomputable def volume {n : Nat} (L : T →+ Cube n) (v : Fin n → T) : Bit :=
  (Pi.basisFun Bit (Fin n)).det (L ∘ v)

theorem product_top {n : Nat} (A : Cube n) (L : T →+ Cube n) (v : Fin n → T) :
    iter (List.ofFn v) (fun x => affineProduct A (L x)) 0=volume L v := by
  rw [Zaremsky.LeadingForms.product_top,volume,Pi.basisFun_det_apply]
  rfl

theorem volume_zero_iff {n : Nat} (L : T →+ Cube n) :
    (∀ v, volume L v=0) ↔ ¬ Function.Surjective L := by
  classical
  let E := Pi.basisFun Bit (Fin n)
  constructor
  · intro h hs
    choose v hv using fun i => hs (E i)
    have he : L ∘ v = E := funext hv
    have hh := h v
    rw [volume,he,Module.Basis.det_self] at hh
    exact one_ne_zero hh
  · intro hn v
    by_contra! hv
    have hh : IsUnit (E.det (L ∘ v)) := isUnit_iff_ne_zero.mpr hv
    have hS := ((Module.Basis.is_basis_iff_det E).mpr hh).2
    let R : Submodule Bit (Cube n) := CubicCoordinates.linearize L.range
    have hR : Submodule.span Bit (Set.range (L ∘ v)) ≤ R :=
      Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨v i,rfl⟩)
    rw [hS] at hR
    apply hn
    intro x
    have hx := hR (show x ∈ (⊤ : Submodule Bit (Cube n)) from trivial)
    exact hx

theorem volume_depends {n : Nat} (L : T →+ Cube n) (v w : Fin n → T)
    (h : ∀ i, L (v i)=L (w i)) : volume L v=volume L w :=
  congrArg (Pi.basisFun Bit (Fin n)).det (funext h)

theorem volume_of_zero {n : Nat} (L : T →+ Cube n) (v : Fin n → T)
    (i : Fin n) (hi : L (v i)=0) : volume L v=0 := by
  rw [volume,Pi.basisFun_det_apply]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  change L (v i) j=0
  rw [hi]
  rfl

theorem volume_radical {n : Nat} (L : T →+ Cube n) (hs : Function.Surjective L) (x : T) :
    (∀ i (v : Fin n → T), v i=x → volume L v=0) ↔ L x=0 := by
  classical
  constructor
  · intro h
    funext i
    let E := Pi.basisFun Bit (Fin n)
    let M : Matrix (Fin n) (Fin n) Bit := 1
    choose u hu using fun j => hs (E j)
    let v := Function.update u i x
    have hm : Matrix.of (L ∘ v) = M.updateRow i (L x) := by
      ext j k
      by_cases hj : j=i
      · subst j
        rw [Matrix.updateRow_self]; simp [v]
      · rw [Matrix.updateRow_ne hj]
        have hE : E j k = M j k := by simp [E,M,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,eq_comm]
        change L (Function.update u i x j) k = M j k
        rw [Function.update_of_ne hj,hu,hE]
    have hdet : (M.updateRow i (L x)).det = L x i := by
      have hs : L x = ∑ j, (L x j) • M j := by
        funext j
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        simp [M,Matrix.one_apply]
      conv_lhs => rw [hs]
      rw [Matrix.det_updateRow_sum,Matrix.det_one,smul_eq_mul,mul_one]
    have ht := h i v (Function.update_self _ _ _)
    rw [volume,Pi.basisFun_det_apply,hm,hdet] at ht
    exact ht
  · intro h i v hi
    apply volume_of_zero L v i
    rwa [hi]

theorem restriction_zero_iff {n : Nat} (L : T →+ Cube n) (a : T →+ Bit)
    (ha : a≠0) (hs : Function.Surjective L) :
    (∀ (v : Fin n → a.ker), volume L (fun i => (v i).val)=0) ↔
      ∀ x∈L.ker, a x=0 := by
  have H := volume_zero_iff (L.comp a.ker.subtype)
  change (∀ v : Fin n → a.ker, volume L (fun i => (v i).val)=0) ↔
    ¬ Function.Surjective (L.comp a.ker.subtype) at H
  rw [H]
  constructor
  · intro hn w hw
    by_contra! hW
    have hbit (t : Bit) : t=0 ∨ t=1 := by revert t; decide
    have hw' := (hbit (a w)).resolve_left hW
    apply hn
    intro y
    obtain ⟨v,hv⟩ := hs y
    have hLw : L w=0 := hw
    rcases hbit (a v) with h0|h1
    · exact ⟨⟨v,h0⟩,hv⟩
    · have h : a (v+w)=0 := by rw [map_add,h1,hw']; decide
      refine ⟨⟨v+w,h⟩,?_⟩
      change L (v+w)=y
      rw [map_add,hLw,add_zero]
      exact hv
  · intro Hahn hr
    obtain ⟨w,hw⟩ : ∃ w, a w ≠ 0 := by
      by_contra! h
      exact ha (AddMonoidHom.ext h)
    obtain ⟨v,hv⟩ := hr (L w)
    change L v.val=L w at hv
    have h : w-v.val ∈ L.ker := by
      change L (w-v.val)=0
      rw [map_sub,hv,sub_self]
    have hz := Hahn _ h
    have h0 : a v.val=0 := v.property
    rw [map_sub,h0,sub_zero] at hz
    exact hw hz

theorem joint_not_surj_shared {U : Type*} [AddCommGroup U] [Module Bit U] [Finite U]
    (F G : T →+ U) (hF : Function.Surjective F) (hG : Function.Surjective G)
    (hn : ¬ Function.Surjective (F.prod G)) :
    ∃ a : T →+ Bit, a≠0 ∧ (∀ x∈F.ker, a x=0) ∧ (∀ x∈G.ker, a x=0) := by
  classical
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let M := F.prod G
  let R : Submodule Bit (U×U) := CubicCoordinates.linearize M.range
  have hR : R≠⊤ := by
    intro he
    apply hn
    intro v
    have hv : v∈R := by rw [he]; trivial
    exact hv
  obtain ⟨φ,hφ,hker⟩ := R.exists_dual_map_eq_bot_of_lt_top hR.lt_top inferInstance
  let α : U →+ Bit := φ.toAddMonoidHom.comp (AddMonoidHom.inl U U)
  let β : U →+ Bit := φ.toAddMonoidHom.comp (AddMonoidHom.inr U U)
  have hAB (x y : U) : φ (x,y)=α x+β y := by
    change φ (x,y)=φ (x,0)+φ (0,y)
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using φ.map_add (x,0) (0,y)
  have hrel (x : T) : α (F x)=β (G x) := by
    have hx : (F x,G x)∈R := ⟨x,rfl⟩
    have he : φ (F x,G x) ∈ R.map φ := ⟨_,hx,rfl⟩
    rw [hker,Submodule.mem_bot,hAB] at he
    have hh (a b : Bit) : a+b=0 → a=b := by revert a b; decide
    exact hh _ _ he
  let a := α.comp F
  have hne : a≠0 := by
    intro hzero
    have hf (x : T) : α (F x)=0 := DFunLike.congr_fun hzero x
    have hα (x : U) : α x=0 := by obtain ⟨y,rfl⟩ := hF x; exact hf y
    have hβ (x : U) : β x=0 := by
      obtain ⟨y,rfl⟩ := hG x
      exact (hrel y).symm.trans (hf y)
    apply hφ
    apply LinearMap.ext
    rintro ⟨u,v⟩
    simp [hAB,hα,hβ]
  refine ⟨a,hne,?_,?_⟩
  · intro x hx
    change α (F x)=0
    rw [show F x=0 from hx,map_zero]
  · intro x hx
    change α (F x)=0
    rw [hrel,show G x=0 from hx,map_zero]


theorem joint_radical {n : Nat} (hn : 2≤n) (A B : T →+ Cube n)
    (hs : Function.Surjective (A.prod B)) (x : T)
    (hx : ∀ i (v : Fin n → T), v i=x → volume A v+volume B v=0) : (A.prod B) x=0 := by
  classical
  have hA : Function.Surjective A := fun y => by
    obtain ⟨v,hv⟩ := hs (y,0)
    exact ⟨v,congrArg Prod.fst hv⟩
  have hB : Function.Surjective B := fun y => by
    obtain ⟨v,hv⟩ := hs (0,y)
    exact ⟨v,congrArg Prod.snd hv⟩
  have hother (i : Fin n) : ∃ j : Fin n, j≠i := by
    let a : Fin n := ⟨0,by omega⟩
    let b : Fin n := ⟨1,by omega⟩
    by_cases hi : a=i
    · exact ⟨b,fun h => by
        have hh : b.val=a.val := congrArg Fin.val (h.trans hi.symm)
        exact (by decide : (1:Nat)≠0) hh⟩
    · exact ⟨a,hi⟩
  apply Prod.ext
  · apply (volume_radical A hA x).mp
    intro i v hi
    choose w hw using fun j : Fin n => hs (A (v j),0)
    let z := Function.update w i x
    have hz (j : Fin n) : A (z j)=A (v j) := by
      by_cases h : j=i
      · subst j
        simp [z,hi]
      · simpa [z,Function.update_of_ne h] using congrArg Prod.fst (hw j)
    have ha := hx i z (Function.update_self _ _ _)
    obtain ⟨j,hj⟩ := hother i
    have hZ : B (z j)=0 := by
      have H := congrArg Prod.snd (hw j)
      simpa [z,Function.update_of_ne hj] using H
    rw [volume_depends A z v hz,volume_of_zero B z j hZ,add_zero] at ha
    exact ha
  · apply (volume_radical B hB x).mp
    intro i v hi
    choose w hw using fun j : Fin n => hs (0,B (v j))
    let z := Function.update w i x
    have hz (j : Fin n) : B (z j)=B (v j) := by
      by_cases h : j=i
      · subst j
        simp [z,hi]
      · simpa [z,Function.update_of_ne h] using congrArg Prod.snd (hw j)
    have ha := hx i z (Function.update_self _ _ _)
    obtain ⟨j,hj⟩ := hother i
    have hZ : A (z j)=0 := by
      have H := congrArg Prod.fst (hw j)
      simpa [z,Function.update_of_ne hj] using H
    rw [volume_depends B z v hz,volume_of_zero A z j hZ,zero_add] at ha
    exact ha

theorem triple_shared {n : Nat} (hn : 2 ≤ n) [Finite T] (A B C : T →+ Cube n)
    (hA : Function.Surjective A) (hB : Function.Surjective B) (hC : Function.Surjective C)
    (he : ∀ v, volume A v+volume B v=volume C v) :
    ∃ ℓ : T →+ Bit, ℓ≠0 ∧ (∀ x∈A.ker, ℓ x=0) ∧
      (∀ x∈B.ker, ℓ x=0) ∧ (∀ x∈C.ker, ℓ x=0) := by
  classical
  have hns : ¬ Function.Surjective (A.prod B) := by
    intro hs
    have hk : (A.prod B).ker=C.ker := by
      ext x
      constructor
      · intro h
        apply (volume_radical C hC x).mp
        intro i v hv
        have hA' := congrArg (fun t : Cube n × Cube n => t.1) (show (A.prod B) x=0 from h)
        have hB' := congrArg (fun t : Cube n × Cube n => t.2) (show (A.prod B) x=0 from h)
        rw [← he,volume_of_zero A v i (hv ▸ hA'),volume_of_zero B v i (hv ▸ hB'),add_zero]
      · intro h
        apply joint_radical hn A B hs x
        intro i v hv
        rw [he,volume_of_zero C v i (hv ▸ h)]
    have hi (f : T →+ Cube n) (hf : Function.Surjective f) :
        f.ker.index = Nat.card (Cube n) := by
      rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hf,AddSubgroup.card_top]
    have hj : (A.prod B).ker.index = Nat.card (Cube n) * Nat.card (Cube n) := by
      rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,AddSubgroup.card_top,Nat.card_prod]
    rw [hk,hi C hC] at hj
    have hc : Nat.card (Cube n) = 2^n := by
      rw [Nat.card_eq_fintype_card,Fintype.card_pi_const,ZMod.card]
    have hp : 1 < Nat.card (Cube n) := by
      rw [hc]
      exact one_lt_pow₀ (by decide) (by omega)
    nlinarith
  obtain ⟨ℓ,hℓ,h₁,h₂⟩ := joint_not_surj_shared A B hA hB hns
  refine ⟨ℓ,hℓ,h₁,h₂,(restriction_zero_iff C ℓ hℓ hC).mp ?_⟩
  intro v
  rw [← he,(restriction_zero_iff A ℓ hℓ hA).mpr h₁ v,
    (restriction_zero_iff B ℓ hℓ hB).mpr h₂ v,add_zero]

theorem affineProduct_one {n : Nat} (a x : Cube n) (h : affineProduct a x=1) :
    x=fun j => 1-a j := by
  classical
  funext j
  have hN : a j+x j≠0 := by
    intro hz
    unfold affineProduct at h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz] at h
    exact zero_ne_one h
  have hb (v : Bit) : v=0 ∨ v=1 := by revert v; decide
  have hm := (hb _).resolve_left hN
  rw [← hm,add_sub_cancel_left]

theorem product_const_on {n : Nat} (L : T →+ Cube n) (a : Cube n) (ℓ : T →+ Bit)
    (hℓ : ∀ x∈L.ker, ℓ x=0)
    (x y : T) (hx : affineProduct a (L x)=1) (hy : affineProduct a (L y)=1) :
    ℓ x=ℓ y := by
  have h₀ : x-y ∈ L.ker := by
    change L (x-y)=0
    rw [map_sub,affineProduct_one a (L x) hx,affineProduct_one a (L y) hy,sub_self]
  have h := hℓ _ h₀
  rwa [map_sub,sub_eq_zero] at h

#print axioms triple_shared

end Zaremsky.VolumeForms
