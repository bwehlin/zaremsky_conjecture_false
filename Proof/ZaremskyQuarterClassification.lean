import ZaremskyQuarterBlockKernel

namespace Zaremsky.QuarterArray
open scoped BigOperators

private theorem Law.projection_dim (L : Law) (S : Finset Col)
    (h : ∀ v : Vec, L.gram v=0 → (∀ i∈S, v i=0) → v=0) : 5 ≤ S.card := by
  let W := LinearMap.ker L.gram
  let A : W →ₗ[ℚ] ({i // i∈S} → ℚ) := LinearMap.pi (fun i => (LinearMap.proj i.val).comp W.subtype)
  have hker : LinearMap.ker A=⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro w hw
    have he := LinearMap.mem_ker.mp hw
    apply Subtype.ext
    exact h w.val (LinearMap.mem_ker.mp w.property)
      (fun i hi => congrFun he ⟨i,hi⟩)
  have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hle
  exact (L.gram_psd_dim).2.trans hle

private theorem Law.block_covered (L : Law) (hF : L.FifthBound) {a : Col}
    (ha : L.covered a) : ∀ i∈L.block a, L.covered i := by
  intro i hi
  have hs := (L.block_iff a i).mp hi
  by_cases he : i=a
  · rwa [he]
  obtain ⟨j,hj⟩ := ha
  exact ⟨a,L.good_symm (L.good_of_same_good hF hj hs he)⟩

private theorem Law.only_one_good_block (L : Law) (hF : L.FifthBound)
    (hb : Nat.card {i // L.covered i} ≤6) :
    ∃ a : Col, L.covered a ∧ (L.block a).card=6 := by
  classical
  let C := (Finset.univ : Finset Col).filter L.covered
  have hC (a : Col) : a∈C ↔ L.covered a := by simp [C]
  have hCd : C.card≤6 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hb
    exact hb
  have hd : 5≤C.card :=
    L.projection_dim C (fun v hv he => funext (fun i => by
      by_cases hi : i∈C
      · exact he i hi
      · exact L.kernel_support hF v hv i (fun h => hi ((hC i).mpr h))))
  obtain ⟨a,ha⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  have ha' := (hC a).mp ha
  have hFor (v : Vec) (hv : L.gram v=0) (d : Col)
      (hzero : ∀ i ∈ (L.block d).erase d,v i=0) : v d=0 := by
    have h := L.kernel_block_sum hF v hv d
    rw [←Finset.sum_erase_add _ _ (L.block_self d)] at h
    have H : (∑ i ∈ (L.block d).erase d,v i)=0 := Finset.sum_eq_zero hzero
    rwa [H,zero_add] at h
  have card6 : C.card=6 := by
    have h := L.projection_dim (C.erase a) (fun v hv hzero => by
      have hra : v a=0 := hFor v hv a (fun i hi =>
        hzero i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
          (hC i).mpr (L.block_covered hF ha' i (Finset.mem_erase.mp hi).2)⟩))
      funext i
      by_cases hi : i=a
      · rwa [hi]
      by_cases hh : i∈C
      · exact hzero i (Finset.mem_erase.mpr ⟨hi,hh⟩)
      · exact L.kernel_support hF v hv i (fun hc => hh ((hC i).mpr hc)))
    rw [Finset.card_erase_of_mem ha] at h
    omega
  have hc : C ⊆ L.block a := by
    intro b hb
    by_contra hnb
    have hnb' : ¬L.same a b := fun he => hnb ((L.block_iff a b).mpr he)
    have hne : a≠b := fun he => hnb' (Or.inl he)
    have hb' := (hC b).mp hb
    have h := L.projection_dim ((C.erase a).erase b) (fun v hv hzero => by
      have hra : v a=0 := hFor v hv a (fun i hi => by
        have hi' := (Finset.mem_erase.mp hi).2
        have hne' : i≠b := fun he => hnb (he ▸ hi')
        exact hzero i (Finset.mem_erase.mpr ⟨hne',
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
            (hC i).mpr (L.block_covered hF ha' i hi')⟩⟩))
      have hrb : v b=0 := hFor v hv b (fun i hi => by
        have hi' := (Finset.mem_erase.mp hi).2
        have hne' : i≠a := fun he => hnb' (L.same_symm ((L.block_iff b a).mp (he ▸ hi')))
        exact hzero i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,
          Finset.mem_erase.mpr ⟨hne',(hC i).mpr (L.block_covered hF hb' i hi')⟩⟩))
      funext i
      by_cases hi : i=a
      · rwa [hi]
      by_cases hj : i=b
      · rwa [hj]
      by_cases hh : i∈C
      · exact hzero i (Finset.mem_erase.mpr ⟨hj,Finset.mem_erase.mpr ⟨hi,hh⟩⟩)
      · exact L.kernel_support hF v hv i (fun hc => hh ((hC i).mpr hc)))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm,hb⟩),
      Finset.card_erase_of_mem ha,card6] at h
    omega
  exact ⟨a,ha',by
    rw [Finset.Subset.antisymm (fun i hi => (hC i).mpr (L.block_covered hF ha' i hi)) hc,card6]⟩

/-- Every position must be on a good pair: the alternative with at most
six covered positions forces the impossible six-plus-nine array. -/
theorem Law.all_covered (L : Law) (hF : L.FifthBound) : ∀ i,L.covered i := by
  rcases L.cover_gap with h|h
  · exact h
  obtain ⟨a,⟨b,hb⟩,hcard⟩ := L.only_one_good_block hF h
  exfalso
  apply L.no_good_six (L.block a) hcard
  · intro i hi j hj hij
    have hai := (L.block_iff a i).mp hi
    have haj := (L.block_iff a j).mp hj
    by_cases hia : i=a
    · subst i
      exact L.good_of_same_good hF hb haj hij.symm
    have hi' := L.good_symm (L.good_of_same_good hF hb hai hia)
    exact L.good_of_same_good hF hi' (L.same_trans hF (L.same_symm hai) haj) hij.symm
  · intro i hi j hj
    have hi' := (L.block_iff a i).mp hi
    have hs : ¬L.same i j := fun e => hj ((L.block_iff a j).mpr (L.same_trans hF hi' e))
    have hij : i≠j := fun e => hs (Or.inl e)
    have hn := L.not_same_neg hs
    rw [L.entry_pair i j hij] at hn
    have h : (↑(∑ r,L.y r i*L.y r j):ℚ)≤ -4 := by linarith only [hn]
    exact_mod_cast h

/-- The full quarter law consists of one singleton-negative sample for
each coordinate and nine all-negative samples, in the normalized signs. -/
theorem Law.classify (L : Law) (hF : L.FifthBound) :
    ∃ g : Col → Row, Function.Injective g ∧
      (∀ i,L.singleton (g i) i) ∧
      (∀ r, (∀ i,r≠g i) → ∀ i,L.y r i= -1) := by
  classical
  have h (i : Col) : ∃ r,L.singleton r i := by
    obtain ⟨j,hj⟩ := L.all_covered hF i
    obtain ⟨r,hr,_⟩ := (L.good_singletons hj).1
    exact ⟨r,hr⟩
  let g (i : Col) := (h i).choose
  have hg (i : Col) : L.singleton (g i) i := (h i).choose_spec
  have hi : Function.Injective g := by
    intro a b he
    by_contra hab
    have ha := (hg a).2 b (Ne.symm hab)
    rw [he,(hg b).1] at ha
    contradiction
  refine ⟨g,hi,hg,?_⟩
  let D : Finset Row := Finset.univ.image g
  let E : Finset Row := Finset.univ \ D
  have hc : D.card=15 := by
    rw [show D=Finset.univ.image g from rfl,Finset.card_image_of_injective _ hi,
      Finset.card_univ,Fintype.card_fin]
  have he : E.card=9 := by
    have H := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ,Fintype.card_fin,hc] at H
    exact Nat.add_right_cancel (show E.card+15=9+15 from H)
  intro r hr i
  have him : (∑ r ∈ D,L.y r i)=13 := by
    rw [show D=Finset.univ.image g from rfl,Finset.sum_image (fun _ _ _ _ h => hi h),
      ←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have hh : (∑ j ∈ (Finset.univ : Finset Col).erase i,L.y (g j) i)=14 := by
      have hr := Finset.sum_congr (s₁:=(Finset.univ : Finset Col).erase i) rfl
        (fun j hj => (hg j).2 i (Ne.symm (Finset.mem_erase.mp hj).1))
      rw [hr,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ,Fintype.card_fin]
      decide
    rw [hh,(hg i).1]
    decide
  have hs := Finset.sum_sdiff (f:=fun r => L.y r i) (Finset.subset_univ D)
  rw [him,L.first] at hs
  change (∑ r ∈ E,L.y r i)+13=4 at hs
  have hz : (∑ r ∈ E,(L.y r i+1))=0 := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,he]
    omega
  have hnon (r : Row) : 0≤L.y r i+1 := by rcases L.sign r i with h|h <;> omega
  have hmem : r∈E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
    let ⟨a,_,ha⟩ := Finset.mem_image.mp h
    hr a ha.symm⟩
  have hb := Finset.single_le_sum (fun j _ => hnon j) hmem
  rw [hz] at hb
  have hr' := hnon r
  omega

#print axioms Law.all_covered
#print axioms Law.classify
end Zaremsky.QuarterArray
