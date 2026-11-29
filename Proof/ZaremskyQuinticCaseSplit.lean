import ZaremskyQuinticQuadraticCase

namespace Zaremsky.QuinticCaseSplit
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight Zaremsky.CubicNormalForm
open Zaremsky.QuinticFlatObstructions

private theorem weight_equiv (F : Word → Int) :
    weight (oddMask F) = (Finset.univ.filter (fun a : Label => (walsh F a.val/64)%2=1)).card := by
  classical
  let e := QuadraticMaskSpectrum.wordEquiv
  have he (a : Label) : oddMask F (e.symm a)=1 ↔ (walsh F a.val/64)%2=1 := by
    have hh : oddMask F (e.symm a)=1 ↔ (walsh F (e (e.symm a)).val/64)%2=1 :=
      ZMod.intCast_eq_intCast_iff' _ 1 2
    rwa [e.apply_symm_apply] at hh
  refine (CubicCoordinates.weight_congr (oddMask F) e.symm).symm.trans ?_
  exact congrArg Finset.card (Finset.filter_congr (fun a _ => he a))

theorem no_supported_hyperplane (F : Word → Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a)
    (hd : degree 5 (oddMask F)) (hw : 512≤weight (oddMask F) ∧ weight (oddMask F)<1024)
    (ℓ : V →+ Bit) (a : Bit) (hl : ℓ≠0) (hs : ∀ x,oddMask F x=1 → ℓ x=a) :
    False := by
  obtain ⟨C⟩ := QuinticHyperplane.reduce F h0 hpos hpar hcap hd hw ℓ a hl hs
  exact QuinticQuadraticCase.impossible C h0 hpar hcap hpos

structure PlaneChart (F : Word → Int) where
  H : Type
  [groupH : AddCommGroup H]
  [moduleH : Module Bit H]
  [finiteH : Fintype H]
  E : H×(Bit×Bit) ≃+ V
  b : V
  hcard : Fintype.card H=4096
  hz : ∀ x : H, oddMask F (b+E (x,0))=0
  hdeg : degree 5 (fun p : H×(Bit×Bit) => oddMask F (b+E p))
  hmax : CubicPlane.IsMaximalZero (fun p : H×(Bit×Bit) => oddMask F (b+E p))
  hmin₁ : QuarticWeightGap.Product (fun x : H => oddMask F (b+E (x,(1,0))))
  hmin₂ : QuarticWeightGap.Product (fun x : H => oddMask F (b+E (x,(0,1))))
  hex : let r := fun x : H => oddMask F (b+E (x,(1,1)))
    degree 4 r ∧ 256<weight r ∧ weight r<512

attribute [instance] PlaneChart.groupH PlaneChart.moduleH PlaneChart.finiteH

/-- A genuine denominator-256 mask requires a codimension-two chart
with precisely two minimum quartic slices and one strict exception. -/
theorem candidate_chart (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%128=0) ∨ Nonempty (PlaneChart F) := by
  classical
  rcases QuinticMask.candidate F h0 hpar hcap hpos with h|⟨hd,hlo,hhi⟩
  · exact Or.inl h
  right
  let g := oddMask F
  have hw : 512≤weight g ∧ weight g<1024 := by dsimp only [g]; rw [weight_equiv]; exact ⟨hlo,hhi⟩
  have hcard : Fintype.card V=16384 := by rw [←Nat.card_eq_fintype_card,AffineFibers.ambient_card]
  have hsize : 16*weight g<Fintype.card V := by omega
  have he (t : Bit) : t=0 ∨ t=1 := by revert t; decide
  have hz : ∃ x,g x=0 := by
    by_cases hn : ∃ x,g x=0
    · exact hn
    exfalso
    have hu (x : V) : g x=1 := (he _).resolve_left (fun he => hn ⟨x,he⟩)
    have hw' : weight g=Fintype.card V := by simp [weight,hu]
    omega
  obtain ⟨b,H,J,hHJ,hZ,hJ,hMax⟩ := QuinticCoordinates.maximal_complement_small g hd hz hsize
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  let E := H.prodEquivOfIsCompl J hHJ
  have hZ' (x : H) : g (b+E (x,0))=0 := by
    rw [Submodule.coe_prodEquivOfIsCompl']
    simpa using hZ x
  have hJ' : Fintype.card J≤4 := by rwa [←Nat.card_eq_fintype_card]
  have hjp : Fintype.card J=2^(Module.finrank Bit J) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=Bit) (V:=J))
  have hD : Module.finrank Bit J≤2 := by
    by_cases hn : Module.finrank Bit J≤2
    · exact hn
    exfalso
    have hp : 2^3≤(2:Nat)^(Module.finrank Bit J) := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hjp] at hp
    omega
  have hJ'' : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
    have hd : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
    rcases hd with h|h|h <;> rw [hjp,h] <;> decide
  rcases hJ'' with h1|h2|h4
  · exfalso
    have hj := Fintype.card_le_one_iff_subsingleton.mp h1.le
    have g0 (v : V) : g v=0 := by
      obtain ⟨⟨x,y⟩,hxy⟩ := E.surjective (v-b)
      have h : v=b+E (x,y) := by rw [hxy,add_comm,sub_add_cancel]
      rw [h,hj.elim y 0,hZ']
    have hw' : weight g=0 := by simp [weight,g0,show (0:Bit)≠1 by decide]
    omega
  · exfalso
    obtain ⟨A⟩ := QuarticWeightGap.bit_equiv h2
    let E' := (AddEquiv.prodCongr (AddEquiv.refl H) A).trans E.toAddEquiv
    let ℓ := (AddMonoidHom.snd H Bit).comp E'.symm.toAddMonoidHom
    have hL (x : H) (s : Bit) : ℓ (E' (x,s))=s := congrArg Prod.snd (E'.symm_apply_apply _)
    apply no_supported_hyperplane F h0 hpar hcap hpos hd hw ℓ (ℓ b+1)
    · intro hh
      have he := hL 0 1
      rw [hh,AddMonoidHom.zero_apply] at he
      exact zero_ne_one he
    · intro v hv
      obtain ⟨⟨x,y⟩,hxy⟩ := E'.surjective (v-b)
      have h : v=b+E' (x,y) := by rw [hxy,add_comm,sub_add_cancel]
      rw [h,map_add,hL]
      rcases he y with hy|hy
      · exfalso
        rw [h,hy] at hv
        change g (b+E (x,A 0))=1 at hv
        rw [map_zero,hZ'] at hv
        exact zero_ne_one hv
      · rw [hy]
  let f (p : H×J) := g (b+E p)
  have hF : degree 5 f := degree_affine_pull 5 hd E.toAddEquiv.toAddMonoidHom b
  have hM := CubicNormalForm.maximal_pull g b E.toAddEquiv hMax
  have hbin (j : J) : j+j=0 := binary_add_self j
  have hHcard : Fintype.card H=4096 := by
    have h := Fintype.card_congr E.toEquiv
    rw [Fintype.card_prod,h4,hcard] at h
    omega
  have hwf : weight f=weight g := CubicCoordinates.weight_congr g (E.toEquiv.trans (Equiv.addLeft b))
  have fp : 16*weight f<Fintype.card H*Fintype.card J := by rw [hwf,hHcard,h4]; omega
  have hn (j : J) (hj : j≠0) : 0<weight (fun x : H => f (x,j)) :=
    CubicPlane.slice_ne_zero hM hZ' hbin j hj
  have hg := QuinticSlices.at_most_one f hF hZ' hn fp
  let Min (j : J) : Prop := 16*weight (fun x : H => f (x,j))=Fintype.card H
  have hex : ∃ c : J,c≠0 ∧ ¬Min c := by
    by_contra! hh
    obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [h4])
    obtain ⟨P,_⟩ := CubicCaseExclude.axes h4 hbin j (by simpa using hj)
    apply QuinticSlices.plane_contradicts hF hM hZ' binary_add_self P.toAddMonoidHom P.injective
    intro z hz
    exact hh _ (fun h => hz (P.injective (h.trans (map_zero P).symm)))
  obtain ⟨c,hc,hc'⟩ := hex
  obtain ⟨P,hP⟩ := CubicCaseExclude.axes h4 hbin c hc
  let E' := (AddEquiv.prodCongr (AddEquiv.refl H) P).trans E.toAddEquiv
  let q (p : H×(Bit×Bit)) := g (b+E' p)
  have hd' : degree 5 q := degree_affine_pull 5 hd E'.toAddMonoidHom b
  have hm' := CubicNormalForm.maximal_pull g b E' hMax
  have hz' (x : H) : q (x,0)=0 := by
    change f (x,P 0)=0
    rw [map_zero]
    exact hZ' x
  have hdj (j : Bit×Bit) : degree 4 (fun x : H => q (x,j)) := by
    have h := TopDerivatives.slice_degree_drop 4 hd' (AddMonoidHom.inl H (Bit×Bit)) 0
      (fun x => by simpa using hz' x) (0,j)
    simpa using h
  have hmin (j : Bit×Bit) (hj : j≠0) (hj' : j≠(1,1)) :
      QuarticWeightGap.Product (fun x : H => q (x,j)) := by
    have hJ' : P j ≠ 0 := fun h => hj (P.injective (h.trans (map_zero P).symm))
    have he : P j≠c := fun h => hj' (P.injective (h.trans hP.symm))
    have h := (hg.2 (P j) c hJ' hc he).resolve_right hc'
    change 16*weight (fun x : H => q (x,j))=Fintype.card H at h
    have hp : 0<weight (fun x : H => q (x,j)) := hn _ hJ'
    exact ((QuarticWeightGap.gap_form _ (hdj j) hp).resolve_right (by rw [hHcard] at h ⊢; omega)).2
  refine ⟨{
    H := H
    E := E'
    b := b
    hcard := hHcard
    hz := hz'
    hdeg := hd'
    hmax := hm'
    hmin₁ := hmin (1,0) (by decide) (by decide)
    hmin₂ := hmin (0,1) (by decide) (by decide)
    hex := ?_ }⟩
  refine ⟨hdj _,?_,?_⟩
  · change 256<weight (fun x : H => q (x,(1,1)))
    have hpos' : 0<weight (fun x : H => q (x,(1,1))) := by
      change 0<weight (fun x : H => f (x,P (1,1)))
      rw [hP]
      exact hn c hc
    have H := (QuarticWeightGap.gap_form _ (hdj (1,1)) hpos').resolve_left (fun h => hc' (by
      change 16*weight (fun x : H => f (x,c))=Fintype.card H
      rw [←hP]
      exact h.1))
    rw [hHcard] at H
    omega
  · change weight (fun x : H => q (x,(1,1)))<512
    have ht := hg.1 c
    rw [←hP,hHcard] at ht
    change 8*weight (fun x : H => q (x,(1,1)))<4096 at ht
    omega

#print axioms candidate_chart
end Zaremsky.QuinticCaseSplit
