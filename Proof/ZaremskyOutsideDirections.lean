import ZaremskySixOutsideEdges

namespace Zaremsky.OutsideDirections
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.SixOutsideEdges

variable {I G : Type*} [Fintype I] [DecidableEq I] [AddCommGroup G] [Module Bit G] [Finite G]

private def charge : (I→Bit)→+Bit where
  toFun x := ∑ i,x i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,Finset.sum_add_distrib]

private def evaluate (v : I→G) : (I→Bit)→+G where
  toFun x := ∑ i,x i • v i
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]

private def ind (e : Finset I) : I→Bit := fun i => if i∈e then 1 else 0

private theorem sum_ind (e : Finset I) : charge (ind e)=(e.card:Bit) := by
  change (∑ i : I, if i∈e then (1:Bit) else 0)=_
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  simp [nsmul_eq_mul]

omit [Finite G] in
private theorem eval_ind (v : I→G) (e : Finset I) : evaluate v (ind e)=∑ i∈e,v i := by
  change (∑ i : I,(if i∈e then (1:Bit) else 0) • v i)=_
  simp only [ite_smul,one_smul,zero_smul,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

omit [Fintype I] in
private theorem inj_ind : Function.Injective (ind (I:=I)) := by
  intro a b h
  ext i
  have he := congrFun h i
  by_cases ha : i∈a <;> by_cases hb : i∈b <;> simp_all [ind]

omit [Fintype I] in
private theorem ind_add (e f : Finset I) (h : Disjoint e f) : ind e+ind f=ind (e∪f) := by
  funext i
  have hD := Finset.disjoint_left.mp h
  by_cases he : i∈e <;> by_cases hf : i∈f <;>
    simp_all [ind,Pi.add_apply]

omit [Fintype I] in
private theorem edge_pair {e : Finset I} (hc : e.card=2) (i : I) (hi : i∈e) :
    ∃ j, j≠i ∧ e={i,j} := by
  have h : (e.erase i).card=1 := by rw [Finset.card_erase_of_mem hi,hc]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
  have he : j∈e.erase i := by rw [hj]; exact Finset.mem_singleton_self _
  refine ⟨j,(Finset.mem_erase.mp he).1,?_⟩
  rw [←Finset.insert_erase hi,hj]

omit [Fintype I] [Module Bit G] [Finite G] in
private theorem collisions_disjoint (v : I→G) (hInj : Function.Injective v)
    {e f : Finset I} (he : e.card=2) (hf : f.card=2) (hne : e≠f)
    (h : (∑ i∈e,v i)=∑ i∈f,v i) : Disjoint e f := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,hj',he'⟩ := edge_pair he i hi
  obtain ⟨k,hk',hf'⟩ := edge_pair hf i hj
  rw [he',hf',Finset.sum_insert (by simp [Ne.symm hj']),
      Finset.sum_insert (by simp [Ne.symm hk']),Finset.sum_singleton,Finset.sum_singleton] at h
  have hz := hInj (add_left_cancel h)
  exact hne (by rw [he',hf',hz])

omit [Finite G] in
/-- The even coefficient space is the affine direction space of the
outside labels. Five full vertices or six vertices missing a matching
cannot fit their nine distinct inside differences in affine rank four. -/
theorem small [DecidableEq G] (v : I→G) (hInj : Function.Injective v)
    (hI : Fintype.card I=5 ∨ Fintype.card I=6)
    (E : Finset (Finset I)) (hE : E⊆edges)
    (h5 : Fintype.card I=5 → E=edges)
    (h6 : Fintype.card I=6 → (↑(edges\E) : Set (Finset I)).PairwiseDisjoint id)
    (hcard : (E.image (fun e => ∑ i∈e,v i)).card≤9) :
    ∃ U : AddSubgroup G, Nat.card U≤8 ∧ ∀ i j,v i+v j∈U := by
  classical
  let K := (charge (I:=I)).ker
  let F := (evaluate v).comp K.subtype
  let U := F.range
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hCharge : Function.Surjective (charge (I:=I)) := by
    intro b
    let i : I := Classical.arbitrary I
    refine ⟨Pi.single i b,?_⟩
    change (∑ j : I, Pi.single i b j)=b
    simp [Pi.single_apply]
  have hK : Nat.card K*2=2^(Fintype.card I) := by
    have h := K.card_mul_index
    dsimp only [K] at h
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hCharge,AddSubgroup.card_top,
      Nat.card_eq_fintype_card (α:=Bit),ZMod.card,Nat.card_eq_fintype_card (α:=I→Bit),
      Fintype.card_fun,ZMod.card] at h
    exact h
  have hA : Nat.card F.ker*Nat.card U=Nat.card K := by
    have h := F.ker.card_mul_index
    rwa [AddSubgroup.index_ker] at h
  have he (e : Finset I) (he : e∈edges) : charge (ind e)=0 := by
    have hc := (Finset.mem_powersetCard.mp he).2
    rw [sum_ind,hc]
    decide
  let z (e : Finset I) (he' : e∈edges) : K := ⟨ind e,he e he'⟩
  have hz (e : Finset I) (he' : e∈edges) : F (z e he')=∑ i∈e,v i := eval_ind v e
  have hRel {e f : Finset I} (he : e∈E) (hf : f∈E) (hne : e≠f)
      (h : (∑ i∈e,v i)=∑ i∈f,v i) :
      ∃ x : F.ker,x.val.val=ind (e∪f) ∧ x≠0 := by
    let p := z e (hE he)+z f (hE hf)
    have hh : F p=0 := by
      change F (z e (hE he)+z f (hE hf))=0
      rw [map_add,hz e (hE he),hz f (hE hf),h,CubicNormalForm.binary_add_self]
    refine ⟨⟨p,hh⟩,?_,?_⟩
    · change ind e+ind f=ind (e∪f)
      exact ind_add _ _ (collisions_disjoint v hInj (Finset.mem_powersetCard.mp (hE he)).2
        (Finset.mem_powersetCard.mp (hE hf)).2 hne h)
    · intro hzero
      have hh : ind e+ind f=0 := congrArg (fun y : F.ker => y.val.val) hzero
      have H : ind e=ind f := by
        have H := congrArg (fun z : I→Bit => z+ind f) hh
        change ind e+ind f+ind f=0+ind f at H
        rwa [add_assoc,CubicNormalForm.binary_add_self,add_zero,zero_add] at H
      exact hne (inj_ind H)
  refine ⟨U,?_,?_⟩
  · by_cases hU : Nat.card U≤8
    · exact hU
    exfalso
    have hker (N : Nat) (hN : Nat.card K=N) : Nat.card F.ker*Nat.card U=N := hA.trans hN
    rcases hI with hI|hI
    · have hK' : Nat.card K=16 := by rw [hI] at hK; change Nat.card K*2=32 at hK; omega
      have hprod := hker 16 hK'
      have h1 : Nat.card F.ker≤1 := by
        by_cases hn : Nat.card F.ker≤1
        · exact hn
        exfalso
        have h := Nat.mul_le_mul (show 2≤Nat.card F.ker by omega) (show 9≤Nat.card U by omega)
        omega
      have hinj : Set.InjOn (fun e : Finset I => ∑ i∈e,v i) ↑E := by
        intro e he f hf hh
        by_cases h : e=f
        · exact h
        exfalso
        obtain ⟨x,_,hx⟩ := hRel he hf h hh
        letI : Fintype F.ker := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card] at h1
        exact hx ((Fintype.card_le_one_iff.mp h1) x 0)
      have H := Finset.card_image_of_injOn hinj
      have hE' : E.card=10 := by rw [h5 hI,edges,Finset.card_powersetCard,Finset.card_univ,hI]; decide
      omega
    · have hK' : Nat.card K=32 := by rw [hI] at hK; change Nat.card K*2=64 at hK; omega
      have hprod := hker 32 hK'
      have h2 : Nat.card F.ker≤2 := by
        by_cases hn : Nat.card F.ker≤2
        · exact hn
        exfalso
        have hf : Nat.card F.ker=3 := by
          by_cases H : 4≤Nat.card F.ker
          · have h := Nat.mul_le_mul H (show 9≤Nat.card U by omega)
            omega
          · omega
        rw [hf] at hprod
        omega
      obtain ⟨A,hA,hColl⟩ : ∃ A : Finset I,A.card=4 ∧
          ∀ e∈E, ∀ f∈E, e≠f → (∑ i∈e,v i)=∑ i∈f,v i →
            e⊆A ∧ f⊆A ∧ Disjoint e f := by
        by_cases h : ∃ e∈E,∃ f∈E,e≠f ∧ (∑ i∈e,v i)=∑ i∈f,v i
        · obtain ⟨e,he,f,hf,hne,hd⟩ := h
          obtain ⟨u,hu,huz⟩ := hRel he hf hne hd
          have hd' := collisions_disjoint v hInj (Finset.mem_powersetCard.mp (hE he)).2
            (Finset.mem_powersetCard.mp (hE hf)).2 hne hd
          refine ⟨e∪f,?_,?_⟩
          · rw [Finset.card_union_of_disjoint hd',(Finset.mem_powersetCard.mp (hE he)).2,
              (Finset.mem_powersetCard.mp (hE hf)).2]
          · intro a ha b hb hab hEq
            obtain ⟨w,hw,hwz⟩ := hRel ha hb hab hEq
            letI : Fintype F.ker := Fintype.ofFinite _
            have hwU : w=u := by
              by_cases he : w=u
              · exact he
              exfalso
              have hC : ({w,u,0} : Finset F.ker).card=3 := by
                rw [Finset.card_insert_of_notMem (by simp [he,hwz]),
                  Finset.card_pair huz]
              have h := Finset.card_le_univ ({w,u,0}:Finset F.ker)
              rw [hC,←Nat.card_eq_fintype_card] at h
              omega
            have hZ : a∪b=e∪f := inj_ind (hw.symm.trans ((congrArg (fun x : F.ker => x.val.val) hwU).trans hu))
            exact ⟨hZ ▸ Finset.subset_union_left,hZ ▸ Finset.subset_union_right,
              collisions_disjoint v hInj (Finset.mem_powersetCard.mp (hE ha)).2
                (Finset.mem_powersetCard.mp (hE hb)).2 hab hEq⟩
        · obtain ⟨A,hA⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ:Finset I)) (n:=4) (by rw [Finset.card_univ,hI]; decide)
          refine ⟨A,hA.2,?_⟩
          intro e he f hf hne Heq
          exact (h ⟨e,he,f,hf,hne,Heq⟩).elim
      have H := no_small_image E hI hE (fun e => ∑ i∈e,v i) A hA (h6 hI) hColl
      omega
  · intro i j
    by_cases hij : i=j
    · rw [hij,CubicNormalForm.binary_add_self]
      exact U.zero_mem
    have he : ({i,j}:Finset I)∈edges :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hij⟩
    refine ⟨z {i,j} he,?_⟩
    rw [hz {i,j} he,Finset.sum_insert (by simp [hij]),Finset.sum_singleton]

#print axioms small
end Zaremsky.OutsideDirections
