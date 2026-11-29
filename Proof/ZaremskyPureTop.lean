import ZaremskyGeneralMaskCoordinates

namespace Zaremsky.PureTop
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight
open Zaremsky.TopDerivatives Zaremsky.LeadingForms Zaremsky.VolumeForms

private theorem iter_add {T : Type*} [AddCommGroup T]
    (l : List T) (f g : T → Bit) :
    iter l (fun x => f x+g x)=fun x => iter l f x+iter l g x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [iter,ih]
    funext x
    simp only [d]
    ring

private theorem degree_lower_aux {T : Type*} [AddCommGroup T] (n : Nat) (f : T→Bit)
    (h : ∀ l : List T, l.length=n+1 → ∀ x,iter l f x=0) : degree n f := by
  induction n generalizing f with
  | zero =>
    intro x y
    have hz := h [y-x] rfl x
    simp only [iter,d] at hz
    rw [add_comm x,sub_add_cancel] at hz
    exact (by decide : ∀ a b : Bit,a+b=0 → b=a) _ _ hz
  | succ n ih =>
    intro t
    apply ih
    intro l hl x
    rw [iter_comm,←iter]
    exact h (t::l) (by simp [hl]) x

/-- If the top derivatives vanish at one point, a known degree bound
can be lowered without coordinate expansion. -/
theorem degree_lower {T : Type*} [AddCommGroup T] {n : Nat} (f : T→Bit)
    (hf : degree (n+1) f)
    (h : ∀ v : Fin (n+1)→T,iter (List.ofFn v) f 0=0) : degree n f := by
  apply degree_lower_aux
  intro l hl x
  let g : Fin (n+1)→T := fun i => l[i.val]'(by rw [hl]; exact i.isLt)
  have he : List.ofFn g=l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      rw [List.getElem_ofFn]
  have hp := h g
  rw [he] at hp
  rw [iter_top_constant l f (by rwa [hl]) x 0]
  exact hp

/-- A top determinant can be subtracted off by one affine product. -/
theorem subtract_top {T : Type*} [AddCommGroup T] {n : Nat} (f : T→Bit)
    (hf : degree (n+1) f) (L : T→+ Cube (n+1))
    (h : ∀ v,iter (List.ofFn v) f 0=volume L v)
    (A : Cube (n+1)) : degree n (fun x => f x+affineProduct A (L x)) := by
  have hP := degree_affine_pull (n+1) (affineProduct_degree (n+1) A) L 0
  simp only [zero_add] at hP
  apply degree_lower _ (degree_add _ hf hP)
  intro v
  have ht := congrFun (iter_add (List.ofFn v) f (fun x => affineProduct A (L x))) 0
  rw [ht,h v,VolumeForms.product_top,CubicNormalForm.binary_add_self]

section weights
variable {T : Type*} [AddCommGroup T] [Fintype T]

theorem product_indicator {n : Nat} (A x : Cube n) :
    affineProduct A x=(if x=(fun i => 1-A i) then 1 else 0) := by
  have h₁ : affineProduct A x=1 ↔ x=(fun i => 1-A i) := by
    constructor
    · exact affineProduct_one A x
    · intro h
      rw [h,affineProduct]
      have h (i : Fin n) : A i+(1-A i)=1 := by ring
      simp only [h,Finset.prod_const_one]
  by_cases he : x=(fun i => 1-A i)
  · rw [if_pos he,h₁.mpr he]
  · rw [if_neg he]
    have hh := (show ∀ z : Bit,z=0 ∨ z=1 by decide) (affineProduct A x)
    exact hh.resolve_right (fun h => he (h₁.mp h))

noncomputable def ones (f : T→Bit) : Finset T := by
  classical
  exact Finset.univ.filter (fun x => f x=1)

omit [AddCommGroup T] in
theorem ones_mem (f : T→Bit) (x : T) : x∈ones f ↔ f x=1 := by
  classical
  simp [ones]

omit [AddCommGroup T] in
theorem card_ones (f : T→Bit) : (ones f).card=weight f := by
  classical
  rfl

omit [AddCommGroup T] in
theorem weight_xor [DecidableEq T] (f g : T→Bit) :
    weight (fun x => f x+g x)+2*((ones f)∩(ones g)).card=weight f+weight g := by
  classical
  have he : ones (fun x => f x+g x)= (ones f \ ones g) ∪ (ones g \ ones f) := by
    ext x
    simp only [ones_mem,Finset.mem_union,Finset.mem_sdiff]
    exact (by decide : ∀ a b : Bit,(a+b=1) ↔ (a=1 ∧ b≠1) ∨ (b=1 ∧ a≠1)) _ _
  have hd : Disjoint (ones f \ ones g) (ones g \ ones f) := by
    apply Finset.disjoint_left.mpr
    intro x h₁ h₂
    exact (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have ha := Finset.card_sdiff_add_card_eq_card (show ones f ∩ ones g ⊆ ones f from Finset.inter_subset_left)
  have hb := Finset.card_sdiff_add_card_eq_card (show ones f ∩ ones g ⊆ ones g from Finset.inter_subset_right)
  have hA : ones f \ (ones f∩ones g)=ones f \ ones g := by ext x; simp
  have hB : ones g \ (ones f∩ones g)=ones g \ ones f := by ext x; simp
  rw [hA,card_ones] at ha
  rw [hB,card_ones] at hb
  rw [←card_ones,he,Finset.card_union_of_disjoint hd]
  omega

private theorem card_fiber {U : Type*} [AddCommGroup U] [DecidableEq U]
    (L : T→+U) (b : T) :
    (Finset.univ.filter (fun x : T => L x=L b)).card=Nat.card L.ker := by
  classical
  let S := Finset.univ.filter (fun x : T => L x=L b)
  let e : L.ker ≃ {x // x∈S} :=
    ⟨fun x => ⟨b+x.val,by simp [S,map_add,show L x.val=0 from x.property]⟩,
     fun x => ⟨x.val-b,by
       change L (x.val-b)=0
       rw [map_sub,(Finset.mem_filter.mp x.property).2,sub_self]⟩,
     fun x => Subtype.ext (by simp [add_comm]),
     fun x => Subtype.ext (by simp [add_comm])⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem product_weight {n : Nat} (L : T→+Cube n) (A : Cube n) (hL : Function.Surjective L) :
    (2^n)*weight (fun x => affineProduct A (L x))=Fintype.card T := by
  classical
  obtain ⟨b,hb⟩ := hL (fun i => 1-A i)
  rw [←card_ones]
  have h : ones (fun x => affineProduct A (L x))=Finset.univ.filter (fun x : T => L x=L b) := by
    ext x
    rw [ones_mem,Finset.mem_filter,product_indicator,←hb]
    by_cases he : L x=L b <;> simp [he]
  rw [h,card_fiber]
  have he := L.ker.card_mul_index
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hL,AddSubgroup.card_top,
    Nat.card_eq_fintype_card (α:=Cube n),Fintype.card_pi_const,ZMod.card,Nat.card_eq_fintype_card (α:=T)] at he
  simpa only [Nat.mul_comm] using he

private theorem inter_full [DecidableEq T] {n m : Nat} (L : T→+Cube n) (K : T→+Cube m)
    (A : Cube n) (B : Cube m)
    (h : weight (fun x => affineProduct A (L x)) <
      2*((ones (fun x => affineProduct A (L x)))∩(ones (fun x => affineProduct B (K x)))).card) :
    ((ones (fun x => affineProduct A (L x)))∩(ones (fun x => affineProduct B (K x)))).card =
      weight (fun x => affineProduct A (L x)) := by
  classical
  let P := ones (fun x => affineProduct A (L x))
  let Q := ones (fun x => affineProduct B (K x))
  change weight (fun x => affineProduct A (L x))<2*(P∩Q).card at h
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0<(P∩Q).card by omega)
  have hL := (ones_mem _ b).mp (Finset.mem_inter.mp hb).1
  have hK := (ones_mem _ b).mp (Finset.mem_inter.mp hb).2
  have he (x : T) : x∈P ↔ L x=L b := by
    change x ∈ ones (fun x => affineProduct A (L x)) ↔ _
    rw [ones_mem,product_indicator,←affineProduct_one _ _ hL]
    by_cases hz : L x=L b <;> simp [hz]
  have hf (x : T) : x∈Q ↔ K x=K b := by
    change x ∈ ones (fun x => affineProduct B (K x)) ↔ _
    rw [ones_mem,product_indicator,←affineProduct_one _ _ hK]
    by_cases hz : K x=K b <;> simp [hz]
  have hP : P.card=Nat.card L.ker := by
    rw [show P=Finset.univ.filter (fun x : T => L x=L b) from by ext x; simp [he],card_fiber]
  have hI : (P∩Q).card=Nat.card (L.prod K).ker := by
    rw [show P∩Q=Finset.univ.filter (fun x : T => (L.prod K) x=(L.prod K) b) from by
      ext x
      simp only [Finset.mem_inter,he,hf,Finset.mem_filter,Finset.mem_univ,true_and,
        AddMonoidHom.prod_apply,Prod.mk.injEq],card_fiber]
  change P.card<2*(P∩Q).card at h
  rw [hP,hI] at h
  let R := (L.prod K).ker
  have hsub : R≤L.ker := fun x hx => congrArg Prod.fst (show (L.prod K) x=0 from hx)
  have hdvd := AddSubgroup.card_dvd_of_le hsub
  obtain ⟨k,hk⟩ := hdvd
  have hp : 0<Nat.card R := Nat.card_pos
  change Nat.card L.ker<2*Nat.card R at h
  have hk' : k<2 := by
    by_cases hn : 2≤k
    · have hz := Nat.mul_le_mul_left (Nat.card R) hn
      rw [hk] at h
      rw [Nat.mul_comm (Nat.card R) 2] at hz
      omega
    · omega
  have hk0 : k≠0 := by
    intro hz
    rw [hz,mul_zero] at hk
    have h := Nat.card_pos (α:=L.ker)
    omega
  have hs : k=1 := by omega
  change (P∩Q).card=P.card
  rw [hI,hP,hk,hs,mul_one]

end weights

private theorem gap_three : GeneralWeightGap.Gap 3 := by
  intro T _ _ _ f hf hp
  rcases CubicWeightGap.gap_form f hf hp with h|h
  · left
    refine ⟨h.1,?_⟩
    obtain ⟨a,b,c,A,B,C,hs,he⟩ := h.2
    let L : T→+Cube 3 := {
      toFun x := ![a x,b x,c x]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := by intro x y; ext i; fin_cases i <;> simp }
    refine ⟨L,![A,B,C],?_,?_⟩
    · intro v
      obtain ⟨x,hx⟩ := hs (v 0,v 1,v 2)
      refine ⟨x,funext (fun i => ?_)⟩
      have h₀ := congrArg Prod.fst hx
      have h₁ := congrArg (fun p : Bit×Bit×Bit => p.2.1) hx
      have h₂ := congrArg (fun p : Bit×Bit×Bit => p.2.2) hx
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
    · intro x
      rw [he,affineProduct]
      simp [L,Fin.prod_univ_succ,mul_assoc]
  · exact Or.inr (by simp only [←mul_assoc] at h ⊢; omega)

theorem gap_at_least_three (n : Nat) (hn : 3≤n) : GeneralWeightGap.Gap n := by
  by_cases h : 4≤n
  · exact GeneralWeightGap.gap n h
  have h3 : n=3 := by omega
  rw [h3]
  exact gap_three

/-- In the strict low-weight range, a nonzero decomposable top form
forces minimum weight. The degree-lowered difference, if nonzero, is
a larger affine flat by the three-halves gap. -/
theorem minimum_of_pure_top {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]
    {n : Nat} (hn : 3≤n) (f : T→Bit) (hf : degree (n+1) f)
    (hwt : 2^n*weight f<Fintype.card T)
    (L : T→+Cube (n+1)) (hL : Function.Surjective L)
    (h : ∀ v,iter (List.ofFn v) f 0=volume L v) :
    2^(n+1)*weight f=Fintype.card T := by
  classical
  let p := fun x => affineProduct 0 (L x)
  let g := fun x => f x+p x
  have hg : degree n g := subtract_top f hf L h 0
  have hp := product_weight L 0 hL
  change 2^(n+1)*weight p=Fintype.card T at hp
  have hp' : 2*(2^n*weight p)=Fintype.card T := by
    simpa only [pow_succ,pow_one,mul_comm (2^n) 2,mul_assoc] using hp
  have hpg : (fun x => p x+g x)=f := by
    funext x
    dsimp [g]
    rw [←add_assoc,add_comm (p x),add_assoc,CubicNormalForm.binary_add_self,add_zero]
  by_cases hz : weight g=0
  · have hg0 (x : T) : g x=0 := by
      have he : g x≠1 := by
        intro hh
        have hc := Finset.card_pos.mpr ⟨x,(ones_mem _ _).mpr hh⟩
        rw [card_ones,hz] at hc
        omega
      exact ((by decide : ∀ z : Bit,z=0 ∨ z=1) _).resolve_right he
    have he : f=p := by
      funext x
      have h := congrFun hpg x
      rw [hg0 x,add_zero] at h
      exact h.symm
    rwa [he]
  have hb := weight_xor f p
  change weight g+2*((ones f)∩(ones p)).card=weight f+weight p at hb
  have hgb : weight g≤weight f+weight p := by omega
  have hs := Nat.mul_le_mul_left (2^n) hgb
  rw [Nat.mul_add] at hs
  have hleft : 2^n*weight g=Fintype.card T ∧ GeneralSliceSurplus.IsProduct n g := by
    have he := gap_at_least_three n hn g hg (Nat.pos_of_ne_zero hz)
    exact he.resolve_right (by omega)
  have hc (x : Nat) : (2^n)*(2*x)=2*((2^n)*x) := by ring
  have hwt' : weight g=2*weight p := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^n)
    rw [hc,hp']
    exact hleft.1
  have hlt : weight f<2*weight p := by
    have hf : (2^n)*weight f<(2^n)*(2*weight p) := by
      rw [hc,hp']
      exact hwt
    exact Nat.lt_of_mul_lt_mul_left hf
  have hu := weight_xor p g
  rw [hpg,hwt'] at hu
  have hi : weight p<2*((ones p)∩(ones g)).card := by omega
  obtain ⟨K,B,_,hK⟩ := hleft.2
  have he : g=fun x => affineProduct B (K x) := funext hK
  have hs := inter_full L K 0 B
  change weight p < 2*((ones p)∩ones (fun x => affineProduct B (K x))).card →
    ((ones p)∩ones (fun x => affineProduct B (K x))).card=weight p at hs
  rw [←he] at hs
  have hf' : weight f=weight p := by have := hs hi; omega
  rwa [hf']

#print axioms subtract_top
#print axioms minimum_of_pure_top
end Zaremsky.PureTop
