import ZaremskyCoveredGap

namespace Zaremsky.QuarterArray
open scoped BigOperators

/-- Six mutually good positions with strictly negative outside correlations
would produce the impossible six-plus-nine matrices. -/
theorem Law.no_good_six (L : Law) (S : Finset Col) (hS : S.card=6)
    (hgood : ∀ i ∈ S, ∀ j ∈ S, i≠j → L.good i j)
    (hn : ∀ i ∈ S, ∀ j ∉ S, (∑ r,L.y r i*L.y r j) ≤ -4) : False := by
  classical
  let C := {i // i ∈ S}
  let U := {i // i ∉ S}
  have hC : Fintype.card C=6 := by rw [Fintype.card_coe,hS]
  have hU : Fintype.card U=9 := by
    rw [Fintype.card_subtype_compl]
    change Fintype.card Col - Fintype.card C = 9
    rw [Fintype.card_fin,hC]
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let a : C := Classical.arbitrary C
  have hex (i : C) : ∃ j : C, (i:Col)≠(j:Col) := by
    have hh : 1<Fintype.card C := by omega
    have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp hh
    obtain ⟨j,h⟩ := exists_ne i
    exact ⟨j,fun e => h (Subtype.ext e.symm)⟩
  have H (i : C) : ∃! r, L.singleton r i := by
    obtain ⟨j,hj⟩ := hex i
    exact (L.good_singletons (hgood i i.property j j.property hj)).1
  have hsign : L.s= -1 := by
    obtain ⟨j,hj⟩ := hex a
    exact L.sign_of_covered ⟨j,hgood a a.property j j.property hj⟩
  let g (i : C) : Row := (H i).choose
  have hg (i : C) : L.singleton (g i) i := (H i).choose_spec.1
  have hginj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hne' : (b:Col)≠(a:Col) := fun e => hne (Subtype.ext e.symm)
    have ha := (hg a).2 b hne'
    rw [hab,(hg b).1] at ha
    contradiction
  let D : Finset Row := Finset.univ.image g
  let E : Finset Row := Finset.univ \ D
  have hD : D.card=6 := by
    dsimp [D]
    rw [Finset.card_image_of_injective _ hginj,Finset.card_univ,hC]
  have hE : E.card=18 := by
    have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ,Fintype.card_fin] at he
    change E.card+D.card=24 at he
    omega
  have hsplit (f : Row → Int) : (∑ r ∈ E, f r)+(∑ i : C, f (g i))=∑ r, f r := by
    have he := Finset.sum_sdiff (f:=f) (Finset.subset_univ D)
    change (∑ r ∈ E, f r)+(∑ r ∈ D, f r)=_ at he
    rw [show (∑ r ∈ D, f r)=∑ i : C, f (g i) by
      exact Finset.sum_image (fun _ _ _ _ heq => hginj heq)] at he
    exact he
  have ha (r : Row) (hr : r ∈ E) (i : C) : L.y r i=L.y r a := by
    by_cases hi : (i:Col)=(a:Col)
    · rw [hi]
    have hh := hgood i i.property a a.property hi
    have hc : (L.separating i a).card=2 := by
      have he := L.sep_count i a
      rw [hh.2] at he
      omega
    have hpair : ({g i,g a}:Finset Row) ⊆ L.separating i a := by
      intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      simp only [Law.separating,Finset.mem_filter,Finset.mem_univ,true_and]
      rcases hr with rfl|rfl
      · rw [(hg i).1,(hg i).2 a (Ne.symm hi)]; decide
      · rw [(hg a).2 i hi,(hg a).1]; decide
    have hsep := Finset.eq_of_subset_of_card_le hpair (by
      rw [hc,Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton]; exact fun h => hi (congrArg Subtype.val (hginj h))),
        Finset.card_singleton])
    by_cases h : L.y r i=L.y r a
    · exact h
    exfalso
    have hmem : r ∈ L.separating i a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
    rw [←hsep,Finset.mem_insert,Finset.mem_singleton] at hmem
    have hnot : r ∉ D := (Finset.mem_sdiff.mp hr).2
    rcases hmem with rfl|rfl <;> exact hnot (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
  have hremoved : (∑ i : C, L.y (g i) a)=4 := by
    have he (i : C) : L.y (g i) a = 1-2*(if i=a then (1:Int) else 0) := by
      by_cases hi : i=a
      · subst i
        rw [(hg a).1,ite_eq_left rfl]; decide
      · rw [ite_eq_right hi,(hg i).2 a (fun e => hi (Subtype.ext e.symm))]; decide
    simp_rw [he]
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hC,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    have hh : (∑ i : C, if i=a then (1:Int) else 0)=1 := by
      rw [Finset.sum_eq_single a]
      · exact ite_eq_left rfl
      · intro i _ hi
        exact ite_eq_right hi
      · simp
    norm_num [hh]
  have hzero : (∑ r ∈ E, L.y r a)=0 := by
    have h := hsplit (fun r => L.y r a)
    rw [hremoved,L.first] at h
    omega
  let P := E.filter (fun r => L.y r a=1)
  let N := E.filter (fun r => L.y r a= -1)
  have hpn : P ∪ N = E := by
    ext r
    simp only [P,N,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun h => (L.sign r a).elim
      (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr ⟨h,e⟩)⟩
  have hdis : Disjoint P N := by
    apply Finset.disjoint_left.mpr
    intro r hp hn
    have hp' : L.y r a=1 := (Finset.mem_filter.mp hp).2
    have hn' : L.y r a= -1 := (Finset.mem_filter.mp hn).2
    omega
  have hr (f : Row → Int) : (∑ r ∈ P, f r)+(∑ r ∈ N, f r) = ∑ r ∈ E, f r := by
    rw [←Finset.sum_union hdis,hpn]
  have hdiff (f : Row → Int) :
      (∑ r ∈ P, f r)-(∑ r ∈ N, f r) = ∑ r ∈ E, L.y r a*f r := by
    rw [←hr]
    have h₁ : (∑ r ∈ P, L.y r a*f r) = ∑ r ∈ P, f r :=
      Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2,one_mul])
    have h₂ : (∑ r ∈ N, L.y r a*f r) = -(∑ r ∈ N, f r) := by
      rw [←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun r hr => by rw [(Finset.mem_filter.mp hr).2,neg_one_mul])
    rw [h₁,h₂,sub_eq_add_neg]
  have hPn : P.card=9 ∧ N.card=9 := by
    have hh := hr (fun _ => 1)
    have hm := hdiff (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hE,hzero] at hh hm
    omega
  have hout (i : C) (j : U) : L.y (g i) j=1 :=
    (hg i).2 j (fun e => j.property (e ▸ i.property))
  have hf (j : U) : (∑ r ∈ E, L.y r j)= -2 := by
    have hh := hsplit (fun r => L.y r j)
    simp only [hout,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hC,L.first] at hh
    omega
  have hcross (j : U) : (∑ r ∈ E, L.y r a*L.y r j) ≤ -8 := by
    have hh := hsplit (fun r => L.y r a*L.y r j)
    simp only [hout,mul_one,hremoved] at hh
    have hb := hn a a.property j j.property
    omega
  have hgram (j k : U) (hjk : j≠k) : (∑ r ∈ E, L.y r a*L.y r j*L.y r k)= -4 := by
    have hh := hsplit (fun r => L.y r a*L.y r j*L.y r k)
    rw [L.triple a j k (fun e => j.property (e ▸ a.property))
      (fun e => k.property (e ▸ a.property)) (fun e => hjk (Subtype.ext e))] at hh
    simp only [hout,mul_one,hremoved] at hh
    omega
  have hprod (r : Row) (hr : r ∈ E) : (∏ j : U, L.y r j)= -1 := by
    have hh := Finset.prod_sdiff (Finset.subset_univ S) (f := L.y r)
    rw [L.product,hsign] at hh
    have hs : (∏ i ∈ S, L.y r i)=1 := by
      have h₁ := Finset.prod_congr (s₁:=S) rfl (fun i hi => ha r hr ⟨i,hi⟩)
      rw [h₁,Finset.prod_const,hS]
      rcases L.sign r a with h|h <;> rw [h] <;> decide
    rw [hs,mul_one,Finset.prod_subtype (p:=fun j => j ∉ S) (Finset.univ \ S) (fun _ => by simp) (L.y r)] at hh
    exact hh
  let eP : Fin 9 ≃ {r // r ∈ P} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hPn.1])).symm
  let eN : Fin 9 ≃ {r // r ∈ N} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hPn.2])).symm
  let eU : Fin 9 ≃ U := (Fintype.equivFinOfCardEq hU).symm
  have hP (f : Row → Int) : (∑ i, f (eP i))=∑ r ∈ P, f r := by
    calc
      _ = ∑ r : {r // r ∈ P}, f r :=
        Fintype.sum_equiv eP _ (fun r : {r // r ∈ P} => f r) (fun _ => rfl)
      _ = _ := (Finset.sum_subtype P (fun _ => Iff.rfl) f).symm
  have hN (f : Row → Int) : (∑ i, f (eN i))=∑ r ∈ N, f r := by
    calc
      _ = ∑ r : {r // r ∈ N}, f r :=
        Fintype.sum_equiv eN _ (fun r : {r // r ∈ N} => f r) (fun _ => rfl)
      _ = _ := (Finset.sum_subtype N (fun _ => Iff.rfl) f).symm
  apply SixPlusNine.matrix_impossible
    (fun i j => L.y (eP i) (eU j)) (fun i j => L.y (eN i) (eU j))
  · intro j
    rw [SixPlusNine.col,hP (fun r => L.y r (eU j))]
    have h₁ := hr (fun r => L.y r (eU j))
    rw [hf] at h₁
    have h₂ := hdiff (fun r => L.y r (eU j))
    have h₃ := hcross (eU j)
    omega
  · intro j
    rw [SixPlusNine.col,hN (fun r => L.y r (eU j))]
    have h₁ := hr (fun r => L.y r (eU j))
    rw [hf] at h₁
    have h₂ := hdiff (fun r => L.y r (eU j))
    have h₃ := hcross (eU j)
    omega
  · exact fun i j => L.sign (eN i) (eU j)
  · intro i
    have hr : (eN i : Row) ∈ E := (Finset.mem_filter.mp (eN i).property).1
    rw [Fintype.prod_equiv eU _ (fun j => L.y (eN i) j) (fun _ => rfl)]
    exact hprod (eN i) hr
  · intro j k
    simp only [hP (fun r => L.y r (eU j)*L.y r (eU k)),
      hN (fun r => L.y r (eU j)*L.y r (eU k))]
    by_cases hj : j=k
    · subst k
      have he (r : Row) : L.y r (eU j)*L.y r (eU j)=1 := by
        rcases L.sign r (eU j) with h|h <;> simp [h]
      simp only [he,Finset.sum_const,nsmul_eq_mul,mul_one,hPn.1,hPn.2,sub_self,ite_true]
    · have he := hgram (eU j) (eU k) (fun e => hj (eU.injective e))
      have hh := hdiff (fun r => L.y r (eU j)*L.y r (eU k))
      rw [ite_eq_right hj]
      simp only [mul_assoc] at he
      omega

#print axioms Law.no_good_six
end Zaremsky.QuarterArray
