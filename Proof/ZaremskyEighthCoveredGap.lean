import ZaremskyEighthCoveredMoments

namespace Zaremsky.EighthCoveredGap
open scoped BigOperators
open Zaremsky.EighthGoodPair

variable {A I : Type*} [Fintype A] [Fintype I] [DecidableEq I]

noncomputable def covered (M : Law A I) : Finset I := by
  classical
  exact Finset.univ.filter (fun i=>∃ j,M.good i j)

omit [DecidableEq I] in
theorem mem_covered (M : Law A I) (i : I) : i∈covered M ↔ ∃ j,M.good i j := by
  classical
  simp [covered]

/-- For an eighth law with at most eleven duplicated slots, seven covered
positions are already impossible. This is the eight-unit version of
the factorial-moment argument, not a quarter-integrality assumption. -/
theorem at_most_six (M : Law A I) (hI : Fintype.card I=15)
    (hDup : (∑ a,M.n a/2)≤11)
    (hP : ∀ i j,i≠j → ¬M.good i j → (∑ a,(M.n a:Int)*(M.y a i*M.y a j))≤24) :
    (covered M).card≤6 := by
  classical
  by_cases h : (covered M).card≤6
  · exact h
  exfalso
  let C := {i // i∈covered M}
  let U := {i // i∉covered M}
  let c := (covered M).card
  have hc : 7≤c := by omega
  have hx (i : C) : ∃ a,M.singleton a i.val ∧ M.n a=2 := by
    obtain ⟨j,hj⟩ := (mem_covered M i.val).mp i.property
    exact M.good_singleton hj
  let atom (i : C) : A := (hx i).choose
  have ha (i : C) : M.singleton (atom i) i.val ∧ M.n (atom i)=2 := (hx i).choose_spec
  have hIAtom : Function.Injective atom := by
    intro i j he
    apply Subtype.ext
    by_cases hh : i.val=j.val
    · exact hh
    exfalso
    have H := (ha i).1.2 j.val (Ne.symm hh)
    rw [he,(ha j).1.1] at H
    contradiction
  let D := (Finset.univ:Finset C).image atom
  have hD : D.card=c := by rw [Finset.card_image_of_injective _ hIAtom,Finset.card_univ,Fintype.card_coe]
  have hD₂ (a : A) (hb : a∈D) : M.n a=2 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact (ha i).2
  have hc11 : c≤11 := by
    have H := Finset.sum_le_sum_of_subset (f:=fun a=>M.n a/2) (Finset.subset_univ D)
    have hOne (a : A) (ha : a∈D) : M.n a/2=1 := by rw [hD₂ a ha]
    rw [Finset.sum_congr rfl hOne,Finset.sum_const,nsmul_eq_mul,mul_one,hD] at H
    norm_num at H
    omega
  let p : Int := Fintype.card U
  have hp : p+(c:Int)=15 := by
    have H := Fintype.card_subtype_compl (fun i=>i∈covered M)
    rw [Fintype.card_coe,hI] at H
    change Fintype.card U=15-c at H
    omega
  let n (a : A) := if a∈D then M.n a-2 else M.n a
  let R := Σ a : A, Fin (n a)
  let y (r : R) (i : U) := -M.y r.1 i.val
  have hDecomp (g : A→Int) :
      (∑ a,(M.n a:Int)*g a) = (∑ r : R,g r.1)+2*(∑ a∈D,g a) := by
    have he (a : A) : (M.n a:Int)*g a=(n a:Int)*g a+2*(if a∈D then g a else 0) := by
      by_cases hh : a∈D
      · simp [n,hh,hD₂ a hh]
      · simp [n,hh]
    have H : (∑ r : R,g r.1)=∑ a : A,(n a:Int)*g a := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [H]
    simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter]
    have heq : Finset.univ.filter (fun a=>a∈D)=D := by ext; simp
    rw [heq]
  have hRC : (Fintype.card R:Int)=18+2*p := by
    have h := hDecomp (fun _=>1)
    simp only [mul_one,M.mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hD] at h
    omega
  have hOutside (a : A) (hb : a∈D) (i : U) : M.y a i.val=1 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact (ha j).1.2 _ (fun e=>i.property (e.symm ▸ j.property))
  have hf (i : U) : (∑ r : R,y r i)=22-2*p := by
    have h := hDecomp (fun a=>M.y a i.val)
    have hh : (∑ a∈D,M.y a i.val)=(c:Int) := by
      rw [Finset.sum_congr rfl (fun a ha=>hOutside a ha i),Finset.sum_const,nsmul_eq_mul,mul_one,hD]
    rw [M.first,hh] at h
    change (∑ r : R,-M.y r.1 i.val)=_
    rw [Finset.sum_neg_distrib]
    omega
  have hpairs (i j : U) (hij : i≠j) : (∑ r : R,y r i*y r j)≤2*p-6 := by
    have hNe : i.val≠j.val := fun h=>hij (Subtype.ext h)
    have hNG : ¬M.good i.val j.val := fun h=>i.property ((mem_covered M _).mpr ⟨j.val,h⟩)
    have h := hDecomp (fun a=>M.y a i.val*M.y a j.val)
    have hh : (∑ a∈D,M.y a i.val*M.y a j.val)=(c:Int) := by
      rw [Finset.sum_congr rfl (fun a ha=>by rw [hOutside a ha i,hOutside a ha j,one_mul]),
        Finset.sum_const,nsmul_eq_mul,mul_one,hD]
    rw [hh] at h
    have H := hP i.val j.val hNe hNG
    change (∑ r : R,(-M.y r.1 i.val)*(-M.y r.1 j.val))≤_
    simp only [neg_mul_neg]
    omega
  have ht (i j k : U) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      (∑ r : R,y r i*y r j*y r k)=30-2*p := by
    have h := hDecomp (fun a=>M.y a i.val*M.y a j.val*M.y a k.val)
    have hh : (∑ a∈D,M.y a i.val*M.y a j.val*M.y a k.val)=(c:Int) := by
      rw [Finset.sum_congr rfl (fun a ha=>by rw [hOutside a ha i,hOutside a ha j,hOutside a ha k,one_mul,one_mul]),
        Finset.sum_const,nsmul_eq_mul,mul_one,hD]
    rw [M.third _ _ _ (fun e=>hij (Subtype.ext e)) (fun e=>hik (Subtype.ext e))
      (fun e=>hjk (Subtype.ext e)),hh] at h
    change (0:Int)=(∑ r : R,M.y r.1 i.val*M.y r.1 j.val*M.y r.1 k.val)+2*(c:Int) at h
    have he (r : R) : y r i*y r j*y r k= -(M.y r.1 i.val*M.y r.1 j.val*M.y r.1 k.val) := by
      dsimp [y]
      ring
    rw [Finset.sum_congr rfl (fun r _=>he r),Finset.sum_neg_distrib]
    omega
  exact EighthCoveredMoments.gap y p (by omega) rfl hRC
    (fun r i=>by rcases M.sign r.1 i.val with h|h <;> simp [y,h]) hf hpairs ht

#print axioms at_most_six
end Zaremsky.EighthCoveredGap
