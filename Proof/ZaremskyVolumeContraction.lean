import ZaremskyVolumeForms

namespace Zaremsky.VolumeContraction
open Zaremsky.AffineBaseline Zaremsky.VolumeForms
variable {T : Type*} [AddCommGroup T]

/-- Two independent vectors in a binary cube can be prescribed as
two rows of a determinant of magnitude one. The row locations can vary. -/
theorem independent_rows {n : Nat} (x y : Cube n) (hx : x≠0) (hy : y≠0)
    (hxy : x≠y) :
    ∃ (i j : Fin n) (v : Fin n → Cube n),
      i≠j ∧ v i=x ∧ v j=y ∧ (Pi.basisFun Bit (Fin n)).det v ≠ 0 := by
  classical
  have hbit : ∀ x : Bit,x=0 ∨ x=1 := by decide
  have h := linearIndepOn_id_pair (K:=Bit) hx (fun c => by
    rcases hbit c with rfl|rfl
    · simpa only [zero_smul] using Ne.symm hy
    · simpa only [one_smul] using hxy)
  let I := h.extend (Set.subset_univ _)
  letI : Fintype I := Fintype.ofFinite _
  let B := Module.Basis.extend h
  have hc : Fintype.card I=n := by
    rw [←Module.finrank_eq_card_basis B,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  let e := Fintype.equivFinOfCardEq hc
  let C := B.reindex e
  let ix : I := ⟨x,Module.Basis.subset_extend h (by simp)⟩
  let iy : I := ⟨y,Module.Basis.subset_extend h (by simp)⟩
  have he (a : I) : C (e a)=a.val := by
    simp only [C,Module.Basis.reindex_apply,B,Module.Basis.extend_apply_self]
    exact congrArg Subtype.val (e.symm_apply_apply a)
  have hn : e ix≠e iy := fun h => hxy (congrArg Subtype.val (e.injective h))
  have hdet : (Pi.basisFun Bit (Fin n)).det C ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Module.Basis.is_basis_iff_det _).mp ⟨C.linearIndependent,C.span_eq⟩)
  exact ⟨e ix,e iy,C,hn,he ix,he iy,hdet⟩

noncomputable def rowSpace {n : Nat} (x : Cube n) : AddSubgroup (Cube n) := by
  classical
  exact if x=0 then ⊤ else (Submodule.span Bit {x}).toAddSubgroup

theorem rowSpace_mem {n : Nat} (x y : Cube n) :
    y∈rowSpace x ↔ x=0 ∨ y=0 ∨ y=x := by
  classical
  by_cases hx : x=0
  · simp [rowSpace,hx]
  simp only [rowSpace,if_neg hx,hx,false_or]
  change y∈Submodule.span Bit {x} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,ha⟩
    have h : ∀ a : Bit,a=0 ∨ a=1 := by decide
    rcases h a with rfl|rfl <;> simp_all
  · intro hh
    rcases hh with h|h
    · subst y
      exact ⟨0,zero_smul _ _⟩
    · subst y
      exact ⟨1,one_smul _ _⟩

theorem volume_pair_zero {n : Nat} (L : T →+ Cube n) (v : Fin n → T) {i j : Fin n} (hij : i≠j)
    (h : L (v j)∈rowSpace (L (v i))) : volume L v=0 := by
  rcases (rowSpace_mem _ _).mp h with h|h|h
  · exact volume_of_zero L v i h
  · exact volume_of_zero L v j h
  · rw [volume,Pi.basisFun_det_apply]
    exact Matrix.det_zero_of_row_eq hij h.symm

theorem pair_radical {n : Nat} (hn : 3≤n) (A B : T →+ Cube n)
    (hs : Function.Surjective (A.prod B)) (x y : T) :
    y∈((rowSpace (A x)).prod (rowSpace (B x))).comap (A.prod B) ↔
      ∀ (i j : Fin n) (v : Fin n → T), i≠j → v i=x → v j=y →
        volume A v+volume B v=0 := by
  classical
  change ((A y∈rowSpace (A x)) ∧ (B y∈rowSpace (B x))) ↔ _
  constructor
  · intro h i j v hij hi hj
    have ha := h.1
    have hb := h.2
    rw [←hi,←hj] at ha hb
    rw [volume_pair_zero A v hij ha,volume_pair_zero B v hij hb,add_zero]
  · intro h
    have third (i j : Fin n) : ∃ k : Fin n,k≠i ∧ k≠j := by
      have hc := Finset.card_insert_le i ({j}:Finset (Fin n))
      have hlt : ({i,j}:Finset (Fin n)).card<((Finset.univ : Finset (Fin n)).card) := by
        rw [Finset.card_univ,Fintype.card_fin]
        simp only [Finset.card_singleton] at hc
        omega
      obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨k,by simpa using hk⟩
    constructor
    · by_contra hc
      have ha : A x≠0 := fun hz => hc ((rowSpace_mem _ _).mpr (Or.inl hz))
      have hb : A y≠0 := fun hz => hc ((rowSpace_mem _ _).mpr (Or.inr (Or.inl hz)))
      have hne : A x≠A y := fun hz => hc ((rowSpace_mem _ _).mpr (Or.inr (Or.inr hz.symm)))
      obtain ⟨i,j,v,hij,hi,hj,hdet⟩ := independent_rows _ _ ha hb hne
      choose u hu using fun k : Fin n => hs (v k,0)
      let w := Function.update (Function.update u i x) j y
      have wi : w i=x := by simp [w,Function.update_of_ne hij]
      have wj : w j=y := by simp [w]
      have hA (k : Fin n) : A (w k)=v k := by
        by_cases hki : k=i
        · subst k; rw [wi,hi]
        by_cases hkj : k=j
        · subst k; rw [wj,hj]
        simpa [w,Function.update_of_ne hki,Function.update_of_ne hkj] using congrArg Prod.fst (hu k)
      obtain ⟨k,hki,hkj⟩ := third i j
      have hB : B (w k)=0 := by
        simpa [w,Function.update_of_ne hki,Function.update_of_ne hkj] using congrArg Prod.snd (hu k)
      have hz := h i j w hij wi wj
      rw [volume_of_zero B w k hB,add_zero,volume,show A ∘ w =v from funext hA] at hz
      exact hdet hz
    · by_contra hc
      have ha : B x≠0 := fun hz => hc ((rowSpace_mem _ _).mpr (Or.inl hz))
      have hb : B y≠0 := fun hz => hc ((rowSpace_mem _ _).mpr (Or.inr (Or.inl hz)))
      have hne : B x≠B y := fun hz => hc ((rowSpace_mem _ _).mpr (Or.inr (Or.inr hz.symm)))
      obtain ⟨i,j,v,hij,hi,hj,hdet⟩ := independent_rows _ _ ha hb hne
      choose u hu using fun k : Fin n => hs (0,v k)
      let w := Function.update (Function.update u i x) j y
      have wi : w i=x := by simp [w,Function.update_of_ne hij]
      have wj : w j=y := by simp [w]
      have hB (k : Fin n) : B (w k)=v k := by
        by_cases hki : k=i
        · subst k; rw [wi,hi]
        by_cases hkj : k=j
        · subst k; rw [wj,hj]
        simpa [w,Function.update_of_ne hki,Function.update_of_ne hkj] using congrArg Prod.snd (hu k)
      obtain ⟨k,hki,hkj⟩ := third i j
      have hA : A (w k)=0 := by
        simpa [w,Function.update_of_ne hki,Function.update_of_ne hkj] using congrArg Prod.fst (hu k)
      have hz := h i j w hij wi wj
      rw [volume_of_zero A w k hA,zero_add,volume,show B ∘ w =v from funext hB] at hz
      exact hdet hz

#print axioms pair_radical
end Zaremsky.VolumeContraction
