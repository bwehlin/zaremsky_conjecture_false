import ZaremskyCubicClassification
import ZaremskyQuarticTwoFlats

namespace Zaremsky.QuarticCaseExclude
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer Zaremsky.CubicNormalForm Zaremsky.TopDerivatives

variable {W J : Type*} [AddCommGroup W] [Module Bit W] [Fintype W] [AddCommGroup J] [Fintype J]

theorem impossible_chart (f₀ : Word → Int)
    (h0 : f₀ FlatRemoval.origin=6) (hpos : ∀ x∈labels, 0≤walsh f₀ x)
    (hpar : ∀ x∈labels, f₀ x%2=w x%2)
    (g : V → Bit) (hg : degree 4 g) (hsize : 8*weight g < Fintype.card V)
    (hmask : ∀ v, g v=((walsh f₀ (encode v).val/32 : Int):Bit))
    (b₀ : V) (e : W×J ≃+ V) (hJ : Fintype.card J=4)
    (hZ : ∀ x, g (b₀+e (x,0))=0) (hbin : ∀ j : J, j+j=0)
    (hM : ∀ (c : V) (K : AddSubgroup V), (∀ x : K, g (c+x.val) = 0) →
      Nat.card K ≤ Nat.card W) : False := by
  classical
  let f (x : W×J) := g (b₀+e x)
  have hf : degree 4 f := degree_affine_pull 4 hg e.toAddMonoidHom b₀
  have hm := maximal_pull g b₀ e hM
  have hc : Fintype.card W * Fintype.card J = Fintype.card V := by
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
  let E : W×(Bit×Bit) ≃+ V := (AddEquiv.prodCongr (AddEquiv.refl W) P).trans e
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
  · apply hc'
    rw [← hP]
    exact hh.1
  · obtain ⟨ℓ,L,Q,R,hℓ,hR,hAlt,hi,h₃⟩ := hh
    exact QuarticTwoFlats.quadratic_exception_impossible q hq hZ' hm' binary_add_self
      a b c₁ d e f ℓ dA dB dC dD dE dF L hs₁ hs₂ h₁ h₂ Q R hR hAlt hℓ hi h₃
  · obtain ⟨a',b',c',d',e',f',A,B,C,D,E',F,hs,h₃⟩ := hh
    exact QuarticTwoFlats.disjoint_exception_impossible f₀ h0 hpos hpar b₀ E binary_add_self
      q hZ' a b c₁ d e f a' b' c' d' e' f' dA dB dC dD dE dF A B C D E' F
      hs₁ hs₂ hs h₁ h₂ h₃ hq (fun x => hmask (b₀+E x))

#print axioms impossible_chart

/-- The genuine step-32 mask has only the hyperplane branch left. -/
theorem candidate_hyperplane (f : Word → Int)
    (h0 : f FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, f a%2=w a%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a%64=0) ∨
      ∃ (g : V → Bit) (b : V) (H J : Submodule Bit V) (_h : IsCompl H J),
        degree 4 g ∧ (∀ v, g v=((walsh f (encode v).val/32 : Int):Bit)) ∧
        (∀ x : H, g (b+x.val)=0) ∧ Nat.card J=2 ∧
        1024 ≤ weight g ∧ weight g < 2048 := by
  classical
  rcases TriangularDegree.next_mask f h0 hpar hcap hpos with h | ⟨hg,hmin,hmax⟩
  · exact Or.inl h
  right
  let g (v : V) : Bit := ((walsh f (encode v).val/32 : Int):Bit)
  have he (v : V) : g v=1 ↔ (walsh f (encode v).val/32)%2=1 :=
    ZMod.intCast_eq_intCast_iff' _ 1 2
  have hcard : weight g = (Finset.univ.filter (fun a : Label => (walsh f a.val/32)%2=1)).card := by
    let e := QuadraticMaskSpectrum.wordEquiv
    have he' (a : Label) : g (e.symm a)=1 ↔ (walsh f a.val/32)%2=1 := by
      have h := he (e.symm a)
      change g (e.symm a)=1 ↔ (walsh f (e (e.symm a)).val/32)%2=1 at h
      rwa [e.apply_symm_apply] at h
    refine (CubicCoordinates.weight_congr g e.symm).symm.trans ?_
    have hf : (Finset.univ.filter (fun a : Label => g (e.symm a)=1)) =
        (Finset.univ.filter (fun a : Label => (walsh f a.val/32)%2=1)) :=
      Finset.filter_congr (fun a _ => he' a)
    exact congrArg Finset.card hf
  have hN : Fintype.card V=16384 := by rw [Fintype.card_pi_const,ZMod.card]; decide
  have hh : 8*weight g<Fintype.card V := by rw [hcard,hN]; omega
  have hZ : ∃ x, g x=0 := by
    by_cases hn : ∃ x, g x=0
    · exact hn
    exfalso
    have hb (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    have H (v : V) : g v=1 := (hb _).resolve_left (fun h => hn ⟨v,h⟩)
    have h : weight g=Fintype.card V := by simp [weight,H]
    omega

  obtain ⟨b,H,J,hJ,hz,hC,hMax⟩ := QuarticCoordinates.maximal_complement_small g hg hZ hh
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  let e := H.prodEquivOfIsCompl J hJ
  have hz' (x : H) : g (b+e (x,0))=0 := by
    rw [Submodule.coe_prodEquivOfIsCompl']
    simpa using hz x
  have hP : 0 < weight g := by rw [hcard]; omega
  have hJ' : Fintype.card J=2^(Module.finrank Bit J) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := J))
  have hC' : Fintype.card J≤4 := by rwa [← Nat.card_eq_fintype_card]
  have hFin : Module.finrank Bit J≤2 := by
    by_contra! H
    have he : 2^3≤(2:Nat)^(Module.finrank Bit J) :=
      pow_le_pow_right₀ (by decide) (by omega)
    rw [← hJ'] at he
    omega
  have hjc : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
    have hr : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
    rcases hr with hr|hr|hr <;> rw [hJ',hr] <;> decide
  rcases hjc with hj|hj|hj
  · have hj' := Fintype.card_le_one_iff_subsingleton.mp hj.le
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hP
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨⟨x,z⟩,hx⟩ := e.surjective (y-b)
    have he : y=b+e (x,z) := by rw [hx,add_comm,sub_add_cancel]
    rw [he,hj'.elim z 0,hz'] at hy'
    exact ((by decide : (0:Bit)≠1) hy').elim
  · exact ⟨g,b,H,J,hJ,hg,fun _ => rfl,hz,by rwa [Nat.card_eq_fintype_card],by omega,by omega⟩
  · exact (impossible_chart f h0 hpos hpar g hg hh (fun _ => rfl) b e.toAddEquiv
      hj hz' binary_add_self hMax).elim

#print axioms candidate_hyperplane

end Zaremsky.QuarticCaseExclude
