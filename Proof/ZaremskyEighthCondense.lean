import ZaremskyOutsideTriple

namespace Zaremsky.EighthCondense
open scoped BigOperators
open Zaremsky.EighthGoodPair Zaremsky.OutsideTriple

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]

def oddRows (M : Law A I) : Finset A := Finset.univ.filter (fun a=>M.n a=1)
abbrev Outside (B : Finset I) := {i // i∉B}

theorem allplus {J : Type*} [Fintype J] [DecidableEq J] :
    triple (fun _ : J=>(1:Int)) = (Fintype.card J:Int)*(Fintype.card J-1)*(Fintype.card J-2) := by
  rw [scalar _ (fun _=>Or.inl rfl)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  ring

/-- When the active good pairs account for all the half-paired mass,
the distinct odd rows carry the entire remaining outsider third moment. -/
theorem condense (M : Law A I) (B : Finset I) (hB : 2≤B.card)
    (hGood : ∀ i∈B,∀ j∈B,i≠j → M.good i j)
    (hMass : (∑ a,M.n a/2)=B.card) :
    ((oddRows M).card + 2*B.card=48) ∧ M.s= -1 ∧
    (∀ a∈oddRows M,∀ i∈B,∀ j∈B,M.y a i=M.y a j) ∧
    ((∑ a∈oddRows M,triple (fun i : Outside B=>M.y a i.val)) =
      -2*(B.card:Int)*(Fintype.card (Outside B):Int)*(Fintype.card (Outside B)-1)*(Fintype.card (Outside B)-2)) := by
  classical
  let C := {i // i∈B}
  have hx (i : C) : ∃ a,M.singleton a i.val ∧ M.n a=2 := by
    obtain ⟨j,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card (s:={i.val}) (t:=B) (by
      rw [Finset.card_singleton]; omega)
    have hne : i.val≠j := fun h=>hj.2 (Finset.mem_singleton.mpr h.symm)
    exact M.good_singleton (hGood _ i.property _ hj.1 hne)
  let atom (i : C) : A := (hx i).choose
  have hAt (i : C) : M.singleton (atom i) i.val ∧ M.n (atom i)=2 := (hx i).choose_spec
  have hI : Function.Injective atom := by
    intro i j he
    apply Subtype.ext
    by_cases hh : i.val=j.val
    · exact hh
    exfalso
    have H := (hAt i).1.2 j.val (Ne.symm hh)
    rw [he,(hAt j).1.1] at H
    contradiction
  let D := (Finset.univ : Finset C).image atom
  have hD : D.card=B.card := by rw [Finset.card_image_of_injective _ hI,Finset.card_univ,Fintype.card_coe]
  have hDN (a : A) (ha : a∈D) : M.n a=2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact (hAt i).2
  have hRes (a : A) (ha : a∉D) : M.n a≤1 := by
    have HD : (∑ b∈D,M.n b/2)=B.card := by
      have h (b : A) (hb : b∈D) : M.n b/2=1 := by rw [hDN b hb]
      rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,mul_one,hD]
      norm_num
    have H := Finset.sum_le_sum_of_subset (f:=fun b=>M.n b/2) (Finset.subset_univ (insert a D))
    rw [Finset.sum_insert ha,HD,hMass] at H
    omega
  have hDecomp (g : A→Int) :
      (∑ a,(M.n a:Int)*g a)=(∑ a∈oddRows M,g a)+2*(∑ a∈D,g a) := by
    have h (a : A) : (M.n a:Int)*g a=
        (if a∈oddRows M then g a else 0)+2*(if a∈D then g a else 0) := by
      by_cases ha : a∈D
      · simp [hDN a ha,ha,oddRows]
      have hb := hRes a ha
      obtain he|he : M.n a=0 ∨ M.n a=1 := by omega
      all_goals simp [oddRows,he,ha]
    simp only [h,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
    have hE (S : Finset A) : (Finset.univ.filter (fun a=>a∈S))=S := by ext; simp
    rw [hE,hE]
  have hOdd : (oddRows M).card+2*B.card=48 := by
    have H := hDecomp (fun _=>1)
    simp only [mul_one,M.mass,Finset.sum_const,nsmul_eq_mul,hD] at H
    omega
  have hSign : M.s= -1 := by
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<B.card by omega)
    exact M.sign_of_singleton (hAt (⟨i,hi⟩:C)).1
  have hCommon (a : A) (ha : a∈oddRows M) (i : I) (hi : i∈B) (j : I) (hj : j∈B) :
      M.y a i=M.y a j := by
    by_cases h : i=j
    · rw [h]
    let b := atom ⟨i,hi⟩
    let c := atom ⟨j,hj⟩
    have hb := hAt (⟨i,hi⟩:C)
    have hc := hAt (⟨j,hj⟩:C)
    change M.singleton b i ∧ M.n b=2 at hb
    change M.singleton c j ∧ M.n c=2 at hc
    have hn : M.n a=1 := (Finset.mem_filter.mp ha).2
    have hbc : b≠c := fun he=>h (congrArg Subtype.val (hI he))
    have hab : a≠b := fun he=>by rw [he,hb.2] at hn; contradiction
    have hac : a≠c := fun he=>by rw [he,hc.2] at hn; contradiction
    by_cases he : M.y a i=M.y a j
    · exact he
    exfalso
    have hSep : ({a,b,c}:Finset A)⊆M.sep i j := by
      intro x hx
      rw [Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases hx with rfl|rfl|rfl
      · exact he
      · rw [hb.1.1,hb.1.2 j (Ne.symm h)]; decide
      · rw [hc.1.1,hc.1.2 i h]; decide
    have H := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun a=>(M.n a:Int)) hSep (fun _ _ _=>by positivity)
    rw [Finset.sum_insert (by simp [hab,hac]),Finset.sum_insert (by simp [hbc]),Finset.sum_singleton,
      hn,hb.2,hc.2] at H
    have Hs := M.sep_weight i j
    rw [M.mass,(hGood i hi j hj h).2] at Hs
    change (5:Int)≤(∑ x∈M.sep i j,(M.n x:Int)) at H
    change 2*(∑ x∈M.sep i j,(M.n x:Int))=8 at Hs
    omega
  have hMoment :
      ((∑ a∈oddRows M,triple (fun i : Outside B=>M.y a i.val)) =
      -2*(B.card:Int)*(Fintype.card (Outside B):Int)*(Fintype.card (Outside B)-1)*(Fintype.card (Outside B)-2)) := by
    let g (a : A) := triple (fun i : Outside B=>M.y a i.val)
    have hm := sum_moment M (⟨Subtype.val,Subtype.val_injective⟩:Outside B↪I)
    change (∑ a,(M.n a:Int)*g a)=0 at hm
    rw [hDecomp] at hm
    have hd (a : A) (ha : a∈D) : g a = (Fintype.card (Outside B):Int)*
        (Fintype.card (Outside B)-1)*(Fintype.card (Outside B)-2) := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      have he : (fun k : Outside B=>M.y (atom i) k.val) = fun _=>1 := by
        funext k
        exact (hAt i).1.2 k.val (fun h=>k.property (h.symm ▸ i.property))
      exact (congrArg triple he).trans allplus
    rw [Finset.sum_congr rfl hd,Finset.sum_const,nsmul_eq_mul,hD] at hm
    change (∑ a∈oddRows M,g a)=_
    linarith only [hm]
  exact ⟨hOdd,hSign,hCommon,hMoment⟩

#print axioms condense
end Zaremsky.EighthCondense
