import ZaremskyCubicClassification

namespace Zaremsky.QuarticWeightGap
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight
open Zaremsky.CubicNormalForm Zaremsky.TopDerivatives

variable {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]

def coords (a b c d : T →+ Bit) : T →+ (Bit×CubicContractions.Trip) :=
  a.prod (CubicContractions.coords b c d)

def Product (g : T → Bit) : Prop :=
  ∃ (a b c d : T →+ Bit) (A B C D : Bit), Function.Surjective (coords a b c d) ∧
    ∀ x, g x=(A+a x)*(B+b x)*(C+c x)*(D+d x)

omit [Module Bit T] [Fintype T] in
theorem extend_product {W : Type*} [AddCommGroup W] (g : T → Bit)
    (b₀ : T) (E : W×Bit ≃+ T) (q : W → Bit)
    (hq : CubicWeightGap.Product q) (hg : ∀ x s, g (b₀+E (x,s))=s*q x) : Product g := by
  obtain ⟨a,b,c,A,B,C,hs,h⟩ := hq
  let L := (AddMonoidHom.fst W Bit).comp E.symm.toAddMonoidHom
  let S := (AddMonoidHom.snd W Bit).comp E.symm.toAddMonoidHom
  let p := a.comp L
  let r := b.comp L
  let t := c.comp L
  have hL (x : W) (s : Bit) : L (E (x,s))=x := congrArg Prod.fst (E.symm_apply_apply _)
  have hS (x : W) (s : Bit) : S (E (x,s))=s := congrArg Prod.snd (E.symm_apply_apply _)
  refine ⟨S,p,r,t,S b₀,A+p b₀,B+r b₀,C+t b₀,?_,?_⟩
  · intro ⟨s,y⟩
    obtain ⟨x,hx⟩ := hs y
    refine ⟨E (x,s),?_⟩
    change (S (E (x,s)),CubicContractions.coords a b c (L (E (x,s))))=(s,y)
    rw [hS,hL,hx]
  · intro v
    obtain ⟨⟨x,s⟩,hx⟩ := E.surjective (v-b₀)
    have hv : v=b₀+E (x,s) := by rw [hx,add_comm,sub_add_cancel]
    rw [hv,hg,h]
    have hp : p (E (x,s))=a x := congrArg a (hL x s)
    have hr : r (E (x,s))=b x := congrArg b (hL x s)
    have ht : t (E (x,s))=c x := congrArg c (hL x s)
    simp only [map_add,hS,hp,hr,ht]
    have h₁ (a b : Bit) : a+(a+b)=b := by revert a b; decide
    have h₂ (a b c : Bit) : (a+b)+(b+c)=a+c := by revert a b c; decide
    simp only [h₁,h₂,mul_assoc]

/-- A two-element binary complement can be put into one bit of coordinates. -/
theorem bit_equiv {J : Type*} [AddCommGroup J] [Module Bit J] [Fintype J]
    (hJ : Fintype.card J=2) : Nonempty (Bit ≃+ J) := by
  classical
  obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [hJ])
  have hj' : j≠0 := by simpa using hj
  have hcases (y : J) : y=0 ∨ y=j := by
    have hAll : ({0,j} : Finset J) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,hJ,Finset.card_pair (Ne.symm hj')]
    have h := Finset.mem_univ y
    rw [← hAll] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  let A := CubicPlane.onBit j (binary_add_self j)
  have hA0 : A 0=0 := map_zero _
  have hA1 : A 1=j := by
    change (if (1:Bit)=0 then 0 else j)=j
    exact ite_eq_right (by decide)
  have hAi : Function.Injective A := by
    have hh (s : Bit) : s=0 ∨ s=1 := by revert s; decide
    intro s t he
    rcases hh s with rfl|rfl <;> rcases hh t with rfl|rfl <;> simp_all
  have hAs : Function.Surjective A := by
    intro y
    rcases hcases y with rfl|rfl
    · exact ⟨0,hA0⟩
    · exact ⟨1,hA1⟩
  exact ⟨AddEquiv.ofBijective A ⟨hAi,hAs⟩⟩

theorem slice_degree {W J : Type*} [AddCommGroup W] [AddCommGroup J]
    (q : W×J → Bit) (hq : degree 4 q) (hz : ∀ x, q (x,0)=0) (s : J) :
    degree 3 (fun x : W => q (x,s)) := by
  have h := slice_degree_drop 3 hq (AddMonoidHom.inl W J) 0
    (fun x => by simpa using hz x) (0,s)
  simpa using h

/-- A strict low-weight nonzero quartic attains the minimum exactly in
the indicated affine-flat form; all other weights are at least 1.5 times minimum. -/
theorem gap_form (g : T → Bit) (hg : degree 4 g) (hp : 0<weight g) :
    (16*weight g=Fintype.card T ∧ Product g) ∨ 3*Fintype.card T ≤ 32*weight g := by
  classical
  by_cases hs : 8*weight g<Fintype.card T
  · have hz : ∃ x, g x=0 := by
      by_contra! hn
      have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
      have hf (x : T) : g x=1 := (hb _).resolve_left (hn x)
      have h : weight g=Fintype.card T := by simp [weight,hf]
      omega
    obtain ⟨b,H,J,hHJ,hZ,hcard,hMax⟩ := QuarticCoordinates.maximal_complement_small g hg hz hs
    let : Fact (Nat.Prime 2) := ⟨by decide⟩
    let : Fintype H := Fintype.ofFinite _
    let : Fintype J := Fintype.ofFinite _
    let E := H.prodEquivOfIsCompl J hHJ
    have hbase (x : H) : g (b+E (x,0))=0 := by
      rw [Submodule.coe_prodEquivOfIsCompl']
      simpa using hZ x
    have hJ : Fintype.card J=2^(Module.finrank Bit J) := by
      simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := J))
    have hcard' : Fintype.card J≤4 := by rwa [← Nat.card_eq_fintype_card]
    have hFin : Module.finrank Bit J≤2 := by
      by_contra! hn
      have he : 2^3≤(2:Nat)^(Module.finrank Bit J) :=
        pow_le_pow_right₀ (by decide) (by omega)
      rw [← hJ] at he
      omega
    have hjc : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
      have h : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
      rcases h with h|h|h <;> rw [hJ,h] <;> decide
    rcases hjc with h | h | h
    · have hj := Fintype.card_le_one_iff_subsingleton.mp h.le
      unfold weight at hp
      obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
      have hv := (Finset.mem_filter.mp hv).2
      obtain ⟨⟨x,z⟩,hx⟩ := E.surjective (v-b)
      have he : v=b+E (x,z) := by rw [hx,add_comm,sub_add_cancel]
      rw [he,hj.elim z 0,hbase] at hv
      exact ((by decide : (0:Bit)≠1) hv).elim
    · obtain ⟨D⟩ := bit_equiv h
      let E' := (AddEquiv.prodCongr (AddEquiv.refl H) D).trans E.toAddEquiv
      let f (x : H×Bit) := g (b+E' x)
      let q (x : H) := f (x,1)
      have hd : degree 4 f := degree_affine_pull 4 hg E'.toAddMonoidHom b
      have hz' (x : H) : f (x,0)=0 := by
        change g (b+E (x,D 0))=0
        rw [map_zero]
        exact hbase x
      have htab (x : H) (s : Bit) : f (x,s)=s*q x := by
        have hh (s : Bit) : s=0 ∨ s=1 := by revert s; decide
        rcases hh s with rfl|rfl
        · simpa only [zero_mul] using hz' x
        · simp [q]
      have hw : weight f=weight g :=
        CubicCoordinates.weight_congr g (E'.toEquiv.trans (Equiv.addLeft b))
      have hwt (s : Bit) : weight (fun x : H => f (x,s)) = if s=1 then weight q else 0 := by
        simp only [htab]
        have hh (s : Bit) : s=0 ∨ s=1 := by revert s; decide
        rcases hh s with rfl|rfl <;> simp [weight,show (0:Bit)≠1 by decide]
      have hwq : weight q=weight g := by
        rw [← hw,SliceSurplus.weight_sum]
        simp [hwt]
      have hc : Fintype.card H * 2=Fintype.card T := by
        simpa only [Fintype.card_prod,ZMod.card] using Fintype.card_congr E'.toEquiv
      rcases CubicWeightGap.gap_form q (slice_degree f hd hz' 1) (by rwa [hwq]) with ⟨hm,hQ⟩ | hg'
      · exact Or.inl ⟨by omega,extend_product g b E' q hQ htab⟩
      · right
        omega
    · let f (x : H×J) := g (b+E x)
      let a (y : J) := weight (fun x : H => f (x,y))
      have hf : degree 4 f := degree_affine_pull 4 hg E.toAddEquiv.toAddMonoidHom b
      have hm := maximal_pull g b E.toAddEquiv hMax
      have hw : weight f=weight g :=
        CubicCoordinates.weight_congr g (E.toEquiv.trans (Equiv.addLeft b))
      have hz : a 0=0 := by simp [a,weight,f,hbase,show (0:Bit)≠1 by decide]
      have hc : Fintype.card H*4=Fintype.card T := by
        simpa only [Fintype.card_prod,h] using Fintype.card_congr E.toEquiv
      let P : Finset J := Finset.univ.erase 0
      have hP : P.card=3 := by simp [P,Finset.card_erase_of_mem (Finset.mem_univ (0:J)),h]
      have he : (∑ y ∈ P,a y)=weight g := by
        have hh := Finset.sum_erase_add (Finset.univ : Finset J) a (Finset.mem_univ (0:J))
        rw [hz,add_zero] at hh
        exact hh.trans ((SliceSurplus.weight_sum f).symm.trans hw)
      have hstep (y : J) (hy : y∈P) : Fintype.card H≤8*a y := by
        have hh := CubicWeightGap.gap _ (slice_degree f hf hbase y)
          (CubicPlane.slice_ne_zero hm hbase binary_add_self y (Finset.mem_erase.mp hy).1)
        change 8*a y=Fintype.card H ∨ 3*Fintype.card H ≤ 16*a y at hh
        omega
      have hh := Finset.sum_le_sum (s := P) hstep
      simp only [Finset.sum_const,nsmul_eq_mul,hP,← Finset.mul_sum,he] at hh
      right
      omega
  · right
    omega

#print axioms gap_form
end Zaremsky.QuarticWeightGap
