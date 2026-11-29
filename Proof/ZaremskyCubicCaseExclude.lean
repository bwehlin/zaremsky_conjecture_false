import ZaremskyCubicFlatExclude
import ZaremskyCubicCoordinates

namespace Zaremsky.CubicCaseExclude
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer

private theorem add_self {T : Type*} [AddCommGroup T] [Module Bit T] (t : T) : t+t=0 := by
  have h := add_smul (1:Bit) 1 t
  rw [show (1:Bit)+1=0 by decide,zero_smul,one_smul] at h
  exact h.symm

/-- Put any chosen nonzero slice of a four-element complement at (1,1). -/
theorem axes {J : Type*} [AddCommGroup J] [Fintype J] (hJ : Fintype.card J = 4)
    (he : ∀ x : J, x+x=0) (c : J) (hc : c≠0) :
    ∃ e : (Bit × Bit) ≃+ J, e (1,1)=c := by
  classical
  obtain ⟨a,ha⟩ := CubicPlane.exists_outside ({0,c} : Finset J) (by
    have h : ({0,c} : Finset J).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  let b := a+c
  have hB : b≠0 := by
    intro h
    have H : a+b = a+0 := congrArg (a+·) h
    rw [show a+b=c by dsimp [b]; rw [← add_assoc,he,zero_add],add_zero] at H
    exact ha.2 H.symm
  let P : (Bit × Bit) →+ J :=
    (CubicPlane.onBit a (he a)).comp (AddMonoidHom.fst Bit Bit) +
      (CubicPlane.onBit b (he b)).comp (AddMonoidHom.snd Bit Bit)
  have h1 : P (1,0) = a := by
    change (if (1:Bit)=0 then 0 else a) + (if (0:Bit)=0 then 0 else b) = a
    simp [show (1:Bit) ≠ 0 by decide]
  have h2 : P (0,1) = b := by
    change (if (0:Bit)=0 then 0 else a) + (if (1:Bit)=0 then 0 else b) = b
    simp [show (1:Bit) ≠ 0 by decide]
  have h3 : P (1,1) = c := by
    change (if (1:Bit)=0 then 0 else a) + (if (1:Bit)=0 then 0 else b) = c
    rw [ite_eq_right (show (1:Bit)≠0 by decide),ite_eq_right (show (1:Bit)≠0 by decide)]
    dsimp [b]
    rw [← add_assoc,he,zero_add]
  have hinj : Function.Injective P := by
    intro x y H
    have h : P (x-y)=0 := by rw [map_sub,H,sub_self]
    have hcases : ∀ j : Bit × Bit, j=0 ∨ j=(1,0) ∨ j=(0,1) ∨ j=(1,1) := by decide
    rcases hcases (x-y) with E|E|E|E
    · exact sub_eq_zero.mp E
    · rw [E,h1] at h
      exact (ha.1 h).elim
    · rw [E,h2] at h
      exact (hB h).elim
    · rw [E,h3] at h
      exact (hc h).elim
  have hcard : Fintype.card (Bit × Bit) = Fintype.card J := by rw [hJ,Fintype.card_prod,ZMod.card]
  have hbij : Function.Bijective P := ⟨hinj,(Fintype.bijective_iff_injective_and_card P).mpr ⟨hinj,hcard⟩ |>.2⟩
  exact ⟨AddEquiv.ofBijective P hbij,h3⟩

variable {W : Type*} [AddCommGroup W] [Fintype W]

omit [Fintype W] in
private theorem maximal_pull (g : V → Bit) (b : V) {J : Type*} [AddCommGroup J]
    (e : W × J ≃+ V)
    (hM : ∀ (c : V) (K : AddSubgroup V), (∀ x : K, g (c+x.val) = 0) →
      Nat.card K ≤ Nat.card W) :
    CubicPlane.IsMaximalZero (fun x => g (b+e x)) := by
  intro D c hzero
  let a : D →+ V := e.toAddMonoidHom.comp D.subtype
  have a_inj : Function.Injective a := e.injective.comp Subtype.val_injective
  let A : D ≃ a.range := Equiv.ofBijective (fun x => ⟨a x,⟨x,rfl⟩⟩) ⟨
    fun _ _ eq => a_inj (congrArg (fun v : a.range => v.val) eq), by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩⟩
  rw [Nat.card_congr A]
  apply hM (b+e c) a.range
  rintro ⟨y,x,rfl⟩
  change g (b+e c+e x.val)=0
  rw [add_assoc,← map_add]
  exact hzero x

theorem impossible_chart (F : Word → Int)
    (h0 : F FlatRemoval.origin = 6) (hp : ∀ a ∈ labels, 0 ≤ walsh F a)
    (hpar : ∀ a ∈ labels, F a % 2 = w a % 2)
    (g : V → Bit) (hg : degree 3 g) (hsize : 4*weight g < 16384)
    (hmask : ∀ v : V, g v = ((walsh F (encode v).val / 16 : Int) : Bit))
    (b : V) {J : Type*} [AddCommGroup J] [Fintype J] (hJ : Fintype.card J = 4)
    (e : W × J ≃+ V) (n : Nat) (hn : Fintype.card W = 2^n)
    (hW : ∀ x : W, x+x=0) (hbin : ∀ y : J, y+y=0) (hz : ∀ x, g (b+e (x,0))=0)
    (hM : ∀ (c : V) (K : AddSubgroup V), (∀ x : K, g (c+x.val) = 0) →
      Nat.card K ≤ Nat.card W) : False := by
  classical
  let f (u : W × J) := g (b+e u)
  have hf : degree 3 f := degree_affine_pull 3 hg e.toAddMonoidHom b
  have hm := maximal_pull g b e hM
  have hw₀ : weight f = weight g :=
    CubicCoordinates.weight_congr g (e.toEquiv.trans (Equiv.addLeft b))
  have hcard : Fintype.card W * Fintype.card J = 16384 := by
    have h := Fintype.card_congr e.toEquiv
    rw [Fintype.card_prod,← Nat.card_eq_fintype_card (α := V), Zaremsky.AffineFibers.ambient_card] at h
    exact h
  have hw : 4 * weight f < Fintype.card W * Fintype.card J := by rwa [hw₀,hcard]
  have H := SliceSurplus.at_most_one n hn f hf hz (CubicPlane.slice_ne_zero hm hz hbin) hw
  let Min (j : J) : Prop := 4*weight (fun x : W => f (x,j)) = Fintype.card W
  have hExc : ∃ c : J, c ≠ 0 ∧ ¬ Min c := by
    by_cases hh : ∃ c : J, c≠0 ∧ ¬Min c
    · exact hh
    exfalso
    have Hmin (x : J) (hx : x≠0) : Min x := by
      by_contra hy
      exact hh ⟨x,hx,hy⟩
    obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [hJ])
    obtain ⟨P,_⟩ := axes hJ hbin j (by simpa using hj)
    apply CubicPlane.plane_contradicts hf hm hz hW P.toAddMonoidHom P.injective
    intro z hz'
    exact Hmin _ (fun h => hz' (P.injective (h.trans (map_zero P).symm)))
  obtain ⟨c,hc,hc'⟩ := hExc
  obtain ⟨P,hP⟩ := axes hJ hbin c hc
  let E : W × (Bit × Bit) ≃+ V :=
    (AddEquiv.prodCongr (AddEquiv.refl W) P).trans e
  let q (u : W × (Bit × Bit)) := g (b+E u)
  have hq : degree 3 q := degree_affine_pull 3 hg E.toAddMonoidHom b
  have hz' (x : W) : q (x,0) = 0 := by
    change g (b+e (x,P 0))=0
    rw [map_zero]
    exact hz x
  have hPq (s t : Bit) (h : s≠0 ∨ t≠0) (he : (s,t)≠(1,1)) :
      4*weight (fun x : W => q (x,(s,t))) = Fintype.card W := by
    change Min (P (s,t))
    have hu : (s,t) ≠ 0 := by
      rintro H
      have h1 : s=0 := congrArg Prod.fst H
      have h2 : t=0 := congrArg Prod.snd H
      exact h.elim (fun h => h h1) (fun h => h h2)
    refine (H.2 _ c (fun h => hu (P.injective (h.trans (map_zero P).symm))) hc ?_).resolve_right hc'
    exact fun h => he (P.injective (h.trans hP.symm))
  have hhi : 2*weight (fun x : W => q (x,(1,1))) < Fintype.card W := by
    change 2*weight (fun x : W => f (x,P (1,1))) < Fintype.card W
    rw [hP]
    exact H.1 c
  have hlo : Fintype.card W < 4*weight (fun x : W => q (x,(1,1))) := by
    let r (x : W) := f (x,c)
    have hr : degree 2 r := by
      have hv := slice_degree_two hf (AddMonoidHom.inl W J) 0
        (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hz x) (0,c)
      change degree 2 (fun x : W => f (0+(x,0)+(0,c))) at hv
      simpa only [zero_add,Prod.mk_add_mk,add_zero] using hv
    have hgr := (weight_gap n hn r hr (CubicPlane.slice_ne_zero hm hz hbin c hc)).resolve_left hc'
    have hnn : 0 < Fintype.card W := Fintype.card_pos
    change Fintype.card W < 4*weight (fun x : W => f (x,P (1,1)))
    rw [hP]
    change Fintype.card W < 4*weight r
    omega
  obtain ⟨a₁,b₁,c₁,d₁,A,B,C,D,l,m,r,u,hs,hN⟩ :=
    CubicComplete.normal_form n hn q hq hz' hW
      (hPq 1 0 (Or.inl (by decide)) (by decide))
      (hPq 0 1 (Or.inr (by decide)) (by decide)) hlo hhi
  apply CubicFlatExclude.impossible_form F h0 hp hpar b E a₁ b₁ c₁ d₁ A B C D l m r u hs
  intro x s t
  exact (hmask _).symm.trans (hN x s t)

/-- For raw step sixteen, the codimension-two branch is impossible.
A nondivisible candidate must have a quadratic mask on an affine
hyperplane (the complementary translate of the maximal zero flat). -/
theorem candidate_hyperplane (f : Word → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a) :
    (∀ a ∈ labels, walsh f a % 32 = 0) ∨
      ∃ (g : V → Bit) (b : V) (H J : Submodule Bit V) (_h : IsCompl H J),
        degree 3 g ∧ (∀ v : V, g v = ((walsh f (encode v).val / 16 : Int) : Bit)) ∧
        (∀ x : H, g (b+x.val) = 0) ∧ Nat.card J = 2 ∧
        2048 ≤ weight g ∧ weight g < 4096 := by
  classical
  rcases DenominatorTen.candidate_branch f h0 hpar hcap hpos with h | ⟨q,hq,hmin,hw⟩
  · exact Or.inl h
  right
  let g (v : V) : Bit := (q.eval (QuadraticPolar.bitsWord v) : Bit)
  have hg (v : V) : g v = (walsh f (encode v).val / 16 : Int) := by
    change (q.eval (encode v).val : Bit) =
      ((walsh f (encode v).val / 16 : Int) : Bit)
    apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr
    exact (hq _ (encode v).property).symm
  have he (v : V) : g v = 1 ↔ (walsh f (encode v).val / 16) % 2 = 1 := by
    rw [hg]
    exact ZMod.intCast_eq_intCast_iff' _ 1 2
  have hcard : weight g = (Finset.univ.filter (fun a : Label => (walsh f a.val / 16) % 2 = 1)).card := by
    let e := QuadraticMaskSpectrum.wordEquiv
    have he' (a : Label) : g (e.symm a) = 1 ↔ (walsh f a.val / 16) % 2 = 1 := by
      have h' := he (e.symm a)
      change g (e.symm a) = 1 ↔ (walsh f (e (e.symm a)).val / 16) % 2 = 1 at h'
      rwa [e.apply_symm_apply] at h'
    refine (CubicCoordinates.weight_congr g e.symm).symm.trans ?_
    have hf : (Finset.univ.filter (fun a : Label => g (e.symm a)=1)) =
        (Finset.univ.filter (fun a : Label => (walsh f a.val / 16) % 2 = 1)) :=
      Finset.filter_congr (fun a _ => he' a)
    exact congrArg Finset.card hf
  have hn : Fintype.card V = 16384 := by rw [Fintype.card_pi_const,ZMod.card]; decide
  have hlt : 4 * weight g < Fintype.card V := by rw [hcard,hn]; omega
  have hz : ∃ v, g v = 0 := by
    by_cases hnz : ∃ v, g v = 0
    · exact hnz
    exfalso
    have hb (a : Bit) : a=0 ∨ a=1 := by revert a; decide
    have hall (v : V) : g v = 1 := (hb _).resolve_left (fun h => hnz ⟨v,h⟩)
    have hf : weight g = Fintype.card V := by simp [weight,hall]
    omega
  have hdeg : degree 3 g := cubic_degree q
  obtain ⟨b,H,J,hj,hb,hJ,hMax⟩ := CubicCoordinates.maximal_complement_small g hdeg hz hlt
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype H := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let e := H.prodEquivOfIsCompl J hj
  have he (x : H) : g (b+e (x,0))=0 := by
    rw [Submodule.coe_prodEquivOfIsCompl']
    simpa using hb x
  have hcH : Fintype.card H = 2^(Module.finrank Bit H) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := H))
  have hcJ : Fintype.card J = 2^(Module.finrank Bit J) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := J))
  have hJe : Fintype.card J ≤ 4 := by rwa [← Nat.card_eq_fintype_card]
  have hr : Module.finrank Bit J ≤ 2 := by
    by_contra! h
    have H : 2^3 ≤ (2:Nat)^(Module.finrank Bit J) := pow_le_pow_right₀ (by decide) (by omega)
    rw [← hcJ] at H
    omega
  have hsz : 4*weight g < 16384 := by rwa [← hn]
  have hcases : Module.finrank Bit J = 0 ∨ Module.finrank Bit J = 1 ∨ Module.finrank Bit J = 2 := by omega
  rcases hcases with h|h|h
  · exfalso
    let : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp (by rw [hcJ,h]; decide)
    have hno (v : V) : g v = 0 := by
      obtain ⟨⟨x,y⟩,hx⟩ := e.surjective (v-b)
      have hzero : y=0 := Subsingleton.elim _ _
      rw [hzero] at hx
      have H := he x
      rwa [hx,add_comm,sub_add_cancel] at H
    have hzero : weight g = 0 := by simp [weight,hno,show (0:Bit)≠1 by decide]
    rw [hzero] at hcard
    omega
  · refine ⟨g,b,H,J,hj,hdeg,hg,hb,?_,?_,?_⟩
    · rw [Nat.card_eq_fintype_card,hcJ,h]
      decide
    · exact Eq.mpr (congrArg (fun z : Nat => 2048 ≤ z) hcard) hmin
    · exact Eq.mpr (congrArg (fun z : Nat => z < 4096) hcard) hw
  · exfalso
    have h4 : Fintype.card J = 4 := by rw [hcJ,h]; decide
    exact impossible_chart f h0 hpos hpar g hdeg hsz hg b h4 e.toAddEquiv _ hcH
      add_self add_self he hMax

#print axioms impossible_chart
#print axioms candidate_hyperplane
end Zaremsky.CubicCaseExclude
