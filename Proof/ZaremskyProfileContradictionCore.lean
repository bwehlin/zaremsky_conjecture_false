import ZaremskyProfileNormalize

namespace Zaremsky.ProfileContradiction
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatProfile Zaremsky.FlatExtras Zaremsky.TernaryModel
open Zaremsky.TernaryRankBridge Zaremsky.ProfileSound Zaremsky.ProfileBlocks
open scoped BigOperators
set_option maxHeartbeats 1400000

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

private theorem max_zero_slots (mode : Mode) (x y : D) : mult mode x y 0≤3 := by
  unfold mult
  simp only [true_or,ite_true,zero_add]
  have H := List.count_le_length (a := (0:D)) (l := extraTypes mode x y)
  have hLen : (extraTypes mode x y).length≤3 := by cases mode <;> simp [extraTypes]
  exact H.trans hLen

private theorem sixteen_model_is_impossible (M : Model G R)
    (mode : Mode) (x y : D) (L : Link M mode (mult mode x y))
    (h : verified mode x y) : False := by
  classical
  obtain ⟨⟨d,hd,hm,hS⟩,hC⟩ := h
  have hGram := count_bound L d hd hm
  by_cases hp : mode=.pair
  · rw [ite_eq_left hp] at hS hC
    obtain ⟨z,hz,hZ⟩ := hC
    obtain ⟨i,hi,hu⟩ := one L hz
    have H : Module.finrank T ↥(fullKer M)≤1 := by
      apply nullity_le_one M i
      intro l hli
      have hh : ∀ a∈({z}:Finset D),FlatPropagation.Killed M l (L.e a) := by
        intro a ha
        rw [Finset.mem_singleton.mp ha]
        intro j hj
        rwa [hu j hj]
      funext j
      let a := L.e.symm (M.v j)
      have hau : a∈FlatProfile.closure mode (mult mode x y) {z} := by rw [hZ]; simp
      exact closure_sound L l _ hh a hau j (L.e.apply_symm_apply _).symm
    omega
  · rw [ite_eq_right hp] at hS hC
    have H : Module.finrank T ↥(fullKer M)=0 := by
      apply nullity_zero M
      intro l
      apply TernarySupport.short_free M l.val
      · have hs : TernarySupport.supp l.val⊆Finset.univ.filter (fun j=>M.v j=0) := by
          intro j hj
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _,?_⟩
          by_contra hne
          let a := L.e.symm (M.v j)
          have hA : M.v j=L.e a := (L.e.apply_symm_apply _).symm
          have ha : a≠0 := fun h=>hne (by rw [hA,h,L.zero])
          exact (Finset.mem_filter.mp hj).2 (closure_sound L l ∅ (by simp) a (hC a ha) j hA)
        have hN := Finset.card_le_card hs
        change (TernarySupport.supp l.val).card≤multiplicity M.v 0 at hN
        rw [←L.zero,L.count] at hN
        have hN' := max_zero_slots mode x y
        omega
      · exact congrFun (LinearMap.mem_ker.mp l.property)
    omega

theorem no_model_of_verified (M : Model G R)
    (certifies : ∀ mode x y,valid mode x y → verified mode x y) : False := by
  obtain ⟨mode,x,y,h,⟨L⟩⟩ := ProfileNormalize.normalized M
  exact sixteen_model_is_impossible M mode x y L (certifies _ _ _ h)

#print axioms no_model_of_verified
end Zaremsky.ProfileContradiction
