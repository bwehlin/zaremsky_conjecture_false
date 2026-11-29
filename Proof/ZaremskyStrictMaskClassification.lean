import ZaremskyGeneralPlane

namespace Zaremsky.StrictMaskClassification
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight
open Zaremsky.CubicNormalForm Zaremsky.GeneralSliceSurplus Zaremsky.GeneralPlane
open Zaremsky.VolumeForms Zaremsky.TopDerivatives Zaremsky.QuarticTwoFlats

universe u

def ClassifyDegree (r : Nat) : Prop :=
  ∀ {T : Type u} [AddCommGroup T] [Module Bit T] [Fintype T] (f : T→Bit),
    degree r f → 0<weight f → 2^(r-1)*weight f<Fintype.card T →
    InHyperplane f ∨ TwoFlats r f

private def toCube : Quadruple ≃+ Cube 4 where
  toFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv x := by rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

theorem base : ClassifyDegree.{u} 4 := by
  intro T _ _ _ f hf hp hW
  rcases QuarticClassification.support_or_flats f hf hp hW with h|h
  · exact Or.inl h
  right
  obtain ⟨M,p,s,hM,hf⟩ := h
  let A := toCube.toAddMonoidHom.comp ((AddMonoidHom.fst Quadruple Quadruple).comp M)
  let B := toCube.toAddMonoidHom.comp ((AddMonoidHom.snd Quadruple Quadruple).comp M)
  refine ⟨A,B,toCube p,toCube s,?_,?_⟩
  · rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := hM (toCube.symm a,toCube.symm b)
    refine ⟨x,Prod.ext ?_ ?_⟩
    · change toCube (M x).1=a; rw [congrArg Prod.fst hx,toCube.apply_symm_apply]
    · change toCube (M x).2=b; rw [congrArg Prod.snd hx,toCube.apply_symm_apply]
  · intro x
    rw [hf]
    change (if (M x).1=p then 1 else 0)+(if (M x).2=s then 1 else 0)=
      (if toCube (M x).1=toCube p then 1 else 0)+(if toCube (M x).2=toCube s then 1 else 0)
    simp only [EmbeddingLike.apply_eq_iff_eq]

private theorem transport_two {T U : Type u} [AddCommGroup T] [AddCommGroup U]
    [Module Bit T] [Module Bit U] [Fintype T] [Fintype U]
    {r : Nat} (f : T→Bit) (E : U≃+T) (b : T)
    (h : TwoFlats r (fun u => f (b+E u))) : TwoFlats r f := by
  obtain ⟨A,B,p,q,hS,he⟩ := h
  let A' := A.comp E.symm.toAddMonoidHom
  let B' := B.comp E.symm.toAddMonoidHom
  refine ⟨A',B',A' b+p,B' b+q,hS.comp E.symm.surjective,?_⟩
  intro x
  obtain ⟨y,hy⟩ := E.surjective (x-b)
  have hx : x=b+E y := by rw [hy,add_comm,sub_add_cancel]
  rw [hx]
  change f (b+E y)=_ 
  simp only [map_add]
  have ha : A' (E y)=A y := congrArg A (E.symm_apply_apply _)
  have hb : B' (E y)=B y := congrArg B (E.symm_apply_apply _)
  rw [ha,hb]
  simpa only [add_right_inj] using he y

theorem step {r : Nat} (hr : 4≤r) (prev : ClassifyDegree.{u} r) : ClassifyDegree.{u} (r+1) := by
  intro T _ _ _ g hg hp hs
  classical
  have hsize : 2^r*weight g < Fintype.card T := by simpa using hs
  have hbit (v : Bit) : v=0 ∨ v=1 := by revert v; decide
  have hz : ∃ x,g x=0 := by
    by_cases he : ∃ x,g x=0
    · exact he
    exfalso
    have h1 (x : T) : g x=1 := (hbit _).resolve_left (fun hx => he ⟨x,hx⟩)
    have hw : weight g=Fintype.card T := by simp [weight,h1]
    rw [hw] at hsize
    have H := Nat.mul_le_mul_right (Fintype.card T) (Nat.one_le_pow r 2 (by decide))
    omega
  obtain ⟨b,H,J,hHJ,hZ,hC,hMax⟩ := GeneralMaskCoordinates.maximal_complement_small r hr g hg hz hsize
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  let E := H.prodEquivOfIsCompl J hHJ
  have hbase (x : H) : g (b+E (x,0))=0 := by
    rw [Submodule.coe_prodEquivOfIsCompl']
    simpa using hZ x
  have hcard : Fintype.card J≤4 := by rwa [←Nat.card_eq_fintype_card]
  have hJ : Fintype.card J=2^(Module.finrank Bit J) := by
    simpa only [ZMod.card] using Module.card_eq_pow_finrank (K:=Bit) (V:=J)
  have hj : Module.finrank Bit J≤2 := by
    by_cases he : Module.finrank Bit J≤2
    · exact he
    exfalso
    have hh : 2^3≤(2:Nat)^(Module.finrank Bit J) :=
      pow_le_pow_right₀ (by decide) (by omega)
    rw [←hJ] at hh
    omega
  have hc : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
    have hh : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
    rcases hh with h|h|h <;> rw [hJ,h] <;> decide
  rcases hc with h1|h2|h4
  · have hh := Fintype.card_le_one_iff_subsingleton.mp h1.le
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    have hx := (Finset.mem_filter.mp hx).2
    obtain ⟨⟨y,z⟩,he⟩ := E.surjective (x-b)
    have hxy : x=b+E (y,z) := by rw [he,add_comm,sub_add_cancel]
    rw [hxy,hh.elim z 0,hbase] at hx
    exact (zero_ne_one hx).elim
  · left
    obtain ⟨P⟩ := QuarticWeightGap.bit_equiv h2
    let E' := (AddEquiv.prodCongr (AddEquiv.refl H) P).trans E.toAddEquiv
    let ℓ := (AddMonoidHom.snd H Bit).comp E'.symm.toAddMonoidHom
    have hL (x : H) (t : Bit) : ℓ (E' (x,t))=t := congrArg Prod.snd (E'.symm_apply_apply _)
    refine ⟨ℓ,ℓ b+1,?_,?_⟩
    · intro he
      have hh := hL 0 1
      rw [he,AddMonoidHom.zero_apply] at hh
      exact zero_ne_one hh
    · intro x hx
      obtain ⟨⟨y,z⟩,he⟩ := E'.surjective (x-b)
      have hxy : x=b+E' (y,z) := by rw [he,add_comm,sub_add_cancel]
      rw [hxy,map_add,hL]
      rcases hbit z with hz|hz
      · exfalso
        rw [hxy,hz] at hx
        change g (b+E (y,P 0))=1 at hx
        rw [map_zero,hbase] at hx
        exact zero_ne_one hx
      · rw [hz]
  right
  let q (p : H×J) := g (b+E p)
  have hq : degree (r+1) q := degree_affine_pull _ hg E.toAddEquiv.toAddMonoidHom b
  have hM := maximal_pull g b E.toAddEquiv hMax
  have hbin (j : J) : j+j=0 := binary_add_self j
  have hH := Fintype.card_congr E.toEquiv
  rw [Fintype.card_prod] at hH
  have hw : weight q=weight g := CubicCoordinates.weight_congr g (E.toEquiv.trans (Equiv.addLeft b))
  have hqsize : 2^r*weight q<Fintype.card H*Fintype.card J := by rwa [hw,hH]
  have hz' (x : H) : q (x,0)=0 := hbase x
  have hn (j : J) (h : j≠0) : 0<weight (fun x : H => q (x,j)) :=
    CubicPlane.slice_ne_zero hM hz' hbin j h
  have hd (j : J) : degree r (fun x : H => q (x,j)) := by
    have h := slice_degree_drop r hq (AddMonoidHom.inl H J) 0
      (fun x => by simpa using hz' x) (0,j)
    simpa using h
  let Min (j : J) : Prop := 2^r*weight (fun x : H => q (x,j))=Fintype.card H
  have minP (j : J) (h : j≠0) (hm : Min j) : IsProduct r (fun x : H => q (x,j)) := by
    have hG := GeneralWeightGap.gap r hr _ (hd j) (hn j h)
    have hs : Fintype.card H>0 := Fintype.card_pos
    change 2^r*weight (fun x : H => q (x,j))=Fintype.card H at hm
    exact (hG.resolve_right (by rw [hm]; omega)).2
  have hgap := at_most_one q (2^r) hz' (fun j hj =>
    (GeneralWeightGap.gap r hr _ (hd j) (hn j hj)).imp And.left id) hqsize
  have hex : ∃ c : J,c≠0 ∧ ¬Min c := by
    by_cases he : ∃ c : J,c≠0 ∧ ¬Min c
    · exact he
    exfalso
    obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [h4])
    obtain ⟨P,_⟩ := CubicCaseExclude.axes h4 hbin j (by simpa using hj)
    apply plane_contradicts (by omega : 2≤r) hq hM hz' binary_add_self P.toAddMonoidHom P.injective
    intro k hk
    have hK : P k≠0 := fun h => hk (P.injective (h.trans (map_zero P).symm))
    exact minP _ hK (Classical.byContradiction (fun hn => he ⟨_,hK,hn⟩))
  obtain ⟨c,hc,hc'⟩ := hex
  obtain ⟨P,hP⟩ := CubicCaseExclude.axes h4 hbin c hc
  let E' := (AddEquiv.prodCongr (AddEquiv.refl H) P).trans E.toAddEquiv
  let f (p : H×(Bit×Bit)) := g (b+E' p)
  have hF : degree (r+1) f := degree_affine_pull _ hg E'.toAddMonoidHom b
  have hm := maximal_pull g b E' hMax
  have hZ' (x : H) : f (x,0)=0 := by
    change q (x,P 0)=0
    rw [map_zero]
    exact hz' x
  have hmin (j : Bit×Bit) (hj : j≠0) (hj' : j≠(1,1)) :
      IsProduct r (fun x : H => f (x,j)) := by
    have hK : P j≠0 := fun h => hj (P.injective (h.trans (map_zero P).symm))
    have hne : P j≠c := fun h => hj' (P.injective (h.trans hP.symm))
    exact minP _ hK ((hgap.2 _ _ hK hc hne).resolve_right hc')
  have hma := hmin (1,0) (by decide) (by decide)
  have hmb := hmin (0,1) (by decide) (by decide)
  let p := fun x : H => f (x,(1,1))
  have hpd : degree r p := by
    change degree r (fun x : H => q (x,P (1,1)))
    rw [hP]
    exact hd c
  have hpn : 0<weight p := by
    change 0<weight (fun x : H => q (x,P (1,1)))
    rw [hP]
    exact hn c hc
  have hw₁ : Fintype.card H<2^r*weight p := by
    have hh := (GeneralWeightGap.gap r hr p hpd hpn).resolve_left (fun h => hc' (by
      change 2^r*weight (fun x : H => q (x,c))=Fintype.card H
      rw [←hP]
      exact h.1))
    have hp : Fintype.card H>0 := Fintype.card_pos
    omega
  have hw₂ : 2^(r-1)*weight p<Fintype.card H := by
    have he := hgap.1 c
    rw [←hP] at he
    change 2^r*weight p<2*Fintype.card H at he
    have hpow : (2:Nat)^r=2*(2^(r-1)) := by
      conv_lhs => rw [show r=(r-1)+1 by omega]
      rw [pow_succ,Nat.mul_comm]
    rw [hpow,Nat.mul_assoc] at he
    omega
  rcases prev p hpd hpn hw₂ with h|h
  · obtain ⟨n,rfl⟩ : ∃ n : Nat,r=n+1 := ⟨r-1,by omega⟩
    exact (supported_impossible (by omega : 3≤n) f hF hZ' hm hma hmb hw₁ hw₂ h).elim
  · exact transport_two g E' b (glue (by omega : 3≤r) f hF hZ' hma hmb h)

/-- In every degree at least four, a strictly low-weight mask is
supported by an affine hyperplane, or is the symmetric difference
of two jointly independent affine flats. -/
theorem classify (r : Nat) (hr : 4≤r) : ClassifyDegree.{u} r := by
  induction r,hr using Nat.le_induction with
  | base => exact base
  | succ r hr ih => exact step hr ih

#print axioms classify
end Zaremsky.StrictMaskClassification
