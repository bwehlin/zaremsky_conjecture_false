import ZaremskyQuarticWeightGap
import ZaremskyQuarticTwoFlats

namespace Zaremsky.QuarticClassification
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.CubicNormalForm Zaremsky.TopDerivatives Zaremsky.QuarticTwoFlats Zaremsky.CubicContractions
variable {W J T : Type*} [AddCommGroup W] [Module Bit W] [Fintype W]
  [AddCommGroup J] [Fintype J] [AddCommGroup T] [Fintype T]

/-- Two affine codimension-four flats whose defining functionals are jointly independent. -/
def TwoFlats (g : T → Bit) : Prop :=
  ∃ (M : T →+ Eight) (P Q : Quadruple), Function.Surjective M ∧
    ∀ x, g x=(if (M x).1=P then 1 else 0)+(if (M x).2=Q then 1 else 0)

theorem two_plane_form     (g : T → Bit) (hg : degree 4 g) (hsize : 8*weight g < Fintype.card T)
    (b₀ : T) (e : W×J ≃+ T) (hJ : Fintype.card J=4)
    (hZ : ∀ x, g (b₀+e (x,0))=0) (hbin : ∀ j : J, j+j=0)
    (hM : ∀ (c : T) (K : AddSubgroup T), (∀ x : K, g (c+x.val) = 0) →
      Nat.card K ≤ Nat.card W) : TwoFlats g := by
  classical
  let f (x : W×J) := g (b₀+e x)
  have hf : degree 4 f := degree_affine_pull 4 hg e.toAddMonoidHom b₀
  have hm := maximal_pull g b₀ e hM
  have hc : Fintype.card W * Fintype.card J = Fintype.card T := by
    simpa only [Fintype.card_prod] using Fintype.card_congr e.toEquiv
  have hw : 8*weight f < Fintype.card W * Fintype.card J := by
    have hwg : weight f = weight g := CubicCoordinates.weight_congr g (e.toEquiv.trans (Equiv.addLeft b₀))
    rw [hc,hwg]
    exact hsize
  have H := QuarticSlices.at_most_one f hf hZ (CubicPlane.slice_ne_zero hm hZ hbin) hw
  let Min (j : J) : Prop := 8*weight (fun x : W => f (x,j)) = Fintype.card W
  have hExc : ∃ c : J, c≠0 ∧ ¬Min c := by
    by_cases hh : ∃ c : J, c≠0 ∧ ¬Min c
    · exact hh
    exfalso
    have hmin (x : J) (hx : x≠0) : Min x := by
      apply Classical.byContradiction
      intro hy
      exact hh ⟨x,hx,hy⟩
    obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [hJ])
    obtain ⟨P,_⟩ := CubicCaseExclude.axes hJ hbin j (by simpa using hj)
    apply QuarticSlices.plane_contradicts hf hm hZ binary_add_self P.toAddMonoidHom P.injective
    intro z hz
    exact hmin _ (fun h => hz (P.injective (h.trans (map_zero P).symm)))
  obtain ⟨c,hc,hc'⟩ := hExc
  obtain ⟨P,hP⟩ := CubicCaseExclude.axes hJ hbin c hc
  let E : W×(Bit×Bit) ≃+ T := (AddEquiv.prodCongr (AddEquiv.refl W) P).trans e
  let q (x : W×(Bit×Bit)) := g (b₀+E x)
  have hq : degree 4 q := degree_affine_pull 4 hg E.toAddMonoidHom b₀
  have hm' := maximal_pull g b₀ E hM
  have hZ' (x : W) : q (x,0)=0 := by
    change f (x,P 0)=0
    rw [map_zero]
    exact hZ x
  have hd (j : Bit×Bit) : degree 3 (fun x : W => q (x,j)) := by
    have h := slice_degree_drop 3 hq (AddMonoidHom.inl W (Bit×Bit)) 0
      (fun x => by simpa using hZ' x) (0,j)
    simpa using h
  have hn (j : Bit×Bit) (hj : j≠0) : 0 < weight (fun x : W => q (x,j)) :=
    CubicPlane.slice_ne_zero hm' hZ' (fun y => by revert y; decide) j hj
  have hmin (j : Bit×Bit) (hj : j≠0) (hj' : j≠(1,1)) :
      CubicWeightGap.Product (fun x : W => q (x,j)) := by
    have hJ' : P j ≠ 0 := fun h => hj (P.injective (h.trans (map_zero P).symm))
    have he : P j ≠ c := fun h => hj' (P.injective (h.trans hP.symm))
    have h := (H.2 (P j) c hJ' hc he).resolve_right hc'
    change 8*weight (fun x : W => q (x,j)) = Fintype.card W at h
    have hF : 0<Fintype.card W := Fintype.card_pos
    exact ((CubicWeightGap.gap_form _ (hd j) (hn j hj)).resolve_right (by omega)).2
  obtain ⟨a,b,c₁,dA,dB,dC,hs₁,h₁⟩ := hmin (1,0) (by decide) (by decide)
  obtain ⟨d,e,f,dD,dE,dF,hs₂,h₂⟩ := hmin (0,1) (by decide) (by decide)
  have hEx : 4*weight (fun x : W => q (x,(1,1))) < Fintype.card W := by
    have ht := H.1 c
    rw [← hP] at ht
    exact ht
  rcases low_weight_classification _ (hd (1,1)) (hn (1,1) (by decide)) hEx with hh | hh | hh
  · exfalso
    apply hc'
    rw [← hP]
    exact hh.1
  · obtain ⟨ℓ,L,Q,R,hℓ,hR,hAlt,hi,h₃⟩ := hh
    exact (QuarticTwoFlats.quadratic_exception_impossible q hq hZ' hm' binary_add_self
      a b c₁ d e f ℓ dA dB dC dD dE dF L hs₁ hs₂ h₁ h₂ Q R hR hAlt hℓ hi h₃).elim
  · obtain ⟨a',b',c',d',e',f',A,B,C,D,E',F,hs,h₃⟩ := hh
    obtain ⟨hj,u,v,hform⟩ := QuarticTwoFlats.interpolate q hZ'
      a b c₁ d e f a' b' c' d' e' f' dA dB dC dD dE dF A B C D E' F hs₁ hs₂ hs h₁ h₂ h₃ hq
    obtain ⟨M,hM,hproj⟩ := QuarticTwoFlats.selector_surj (coords a b c₁) (coords d e f)
      hj u v (binary_add_self u) (binary_add_self v)
    let N := M.comp E.symm.toAddMonoidHom
    let target : Eight := ((1,(1-dA,1-dB,1-dC)),(1,(1-dD,1-dE,1-dF)))
    refine ⟨N,(N b₀+target).1,(N b₀+target).2,hM.comp E.symm.surjective,?_⟩
    intro x
    obtain ⟨⟨y,s,t⟩,hy⟩ := E.surjective (x-b₀)
    have hxy : x=b₀+E (y,(s,t)) := by rw [hy,add_comm,sub_add_cancel]
    have hNx : N x=N b₀+M (y,(s,t)) := by
      rw [hxy,map_add]
      change N b₀+M (E.symm (E (y,(s,t)))) = _
      rw [E.symm_apply_apply]
    rw [hNx]
    change g x = (if (N b₀).1 +(M (y,(s,t))).1 = (N b₀).1+target.1 then 1 else 0) +
      (if (N b₀).2 +(M (y,(s,t))).2 = (N b₀).2+target.2 then 1 else 0)
    simp only [add_right_inj,hproj]
    let Y := y+(if t=0 then 0 else u)
    let Z := y+(if s=0 then 0 else v)
    change g x = (if (s,(a Y,b Y,c₁ Y))=target.1 then 1 else 0) +
      (if (t,(d Z,e Z,f Z))=target.2 then 1 else 0)
    have hb (s a b c A B C : Bit) : (if (s,(a,b,c))=(1,(1-A,1-B,1-C)) then 1 else 0) =
        s*((A+a)*(B+b)*(C+c)) := by revert s a b c A B C; decide
    have H := hform y s t
    change g (b₀+E (y,(s,t))) = s*((dA+a Y)*(dB+b Y)*(dC+c₁ Y)) +
      t*((dD+d Z)*(dE+e Z)*(dF+f Z)) at H
    rw [← hxy] at H
    simpa only [target,hb] using H

#print axioms two_plane_form

/-- A strict low-weight quartic is carried by an affine hyperplane, or
is a symmetric difference of two flats with eight independent coordinates. -/
theorem support_or_flats [Module Bit T] (g : T → Bit) (hg : degree 4 g)
    (hp : 0<weight g) (hs : 8*weight g<Fintype.card T) :
    (∃ (ℓ : T →+ Bit) (a : Bit), ℓ≠0 ∧ ∀ x, g x=1 → ℓ x=a) ∨ TwoFlats g := by
  classical
  have hz : ∃ x, g x=0 := by
    by_contra! hn
    have hbit (b : Bit) : b=0 ∨ b=1 := by revert b; decide
    have ht (x : T) : g x=1 := (hbit _).resolve_left (hn x)
    have he : weight g=Fintype.card T := by simp [weight,ht]
    omega
  obtain ⟨b,H,J,hHJ,hZ,hC,hM⟩ := QuarticCoordinates.maximal_complement_small g hg hz hs
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  let E := H.prodEquivOfIsCompl J hHJ
  have hbase (x : H) : g (b+E (x,0))=0 := by
    rw [Submodule.coe_prodEquivOfIsCompl']
    simpa using hZ x
  have hJ : Fintype.card J=2^(Module.finrank Bit J) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K:=Bit) (V:=J))
  have hcard : Fintype.card J≤4 := by rwa [← Nat.card_eq_fintype_card]
  have hdim : Module.finrank Bit J≤2 := by
    by_contra! h
    have hP : 2^3≤(2:Nat)^(Module.finrank Bit J) :=
      pow_le_pow_right₀ (by decide) (by omega)
    rw [← hJ] at hP
    omega
  have hC : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
    have h : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
    rcases h with h|h|h <;> rw [hJ,h] <;> decide
  rcases hC with h|h|h
  · have hj := Fintype.card_le_one_iff_subsingleton.mp h.le
    unfold weight at hp
    obtain ⟨v,hv⟩ := Finset.card_pos.mp hp
    have hv := (Finset.mem_filter.mp hv).2
    obtain ⟨⟨x,y⟩,hxy⟩ := E.surjective (v-b)
    have he : v=b+E (x,y) := by rw [hxy,add_comm,sub_add_cancel]
    rw [he,hj.elim y 0,hbase] at hv
    exact ((by decide : (0:Bit)≠1) hv).elim
  · left
    obtain ⟨A⟩ := QuarticWeightGap.bit_equiv h
    let E' := (AddEquiv.prodCongr (AddEquiv.refl H) A).trans E.toAddEquiv
    let ℓ := (AddMonoidHom.snd H Bit).comp E'.symm.toAddMonoidHom
    have hL (x : H) (s : Bit) : ℓ (E' (x,s))=s :=
      congrArg Prod.snd (E'.symm_apply_apply _)
    refine ⟨ℓ,ℓ b+1,?_,?_⟩
    · intro hh
      have he := hL 0 1
      rw [hh,AddMonoidHom.zero_apply] at he
      exact zero_ne_one he
    · intro v hv
      obtain ⟨⟨x,y⟩,hxy⟩ := E'.surjective (v-b)
      have he : v=b+E' (x,y) := by rw [hxy,add_comm,sub_add_cancel]
      rw [he,map_add,hL]
      have hb (y : Bit) : y=0 ∨ y=1 := by revert y; decide
      rcases hb y with hy|hy
      · exfalso
        rw [he,hy] at hv
        change g (b+E (x,A 0))=1 at hv
        rw [map_zero,hbase] at hv
        exact zero_ne_one hv
      · rw [hy]
  · exact Or.inr (two_plane_form g hg hs b E.toAddEquiv h hbase binary_add_self hM)

#print axioms support_or_flats

end Zaremsky.QuarticClassification
