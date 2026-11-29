import ZaremskyCubicNormalForm
import ZaremskyQuadraticDivisors

namespace Zaremsky.CubicNormalForm
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight

variable {T W J : Type*} [AddCommGroup T] [Fintype T]
  [AddCommGroup W] [Fintype W] [AddCommGroup J] [Fintype J]

def QuadraticCarrier (g : T → Bit) : Prop :=
  ∃ (a : T →+ Bit) (A : Bit) (Q : T → Bit) (B : RankTwoPolar.Form T),
    a ≠ 0 ∧ (∀ x y, B y x = Q (x+y)+Q x+Q y+Q 0) ∧
    (∀ x, B x x=0) ∧ 4 < (QuadraticDivisors.restrictPolar B a).ker.index ∧
    ∀ x, g x = (A+a x)*Q x

theorem binary_add_self {A : Type*} [AddCommGroup A] [Module Bit A] (x : A) : x+x=0 := by
  have H := add_smul (1:Bit) 1 x
  rw [show (1:Bit)+1=0 by decide,zero_smul,one_smul] at H
  exact H.symm

omit [Fintype T] [Fintype W] [Fintype J] in
private theorem transported_rank (π : T →+ W) (ℓ : T →+ Bit) (B : RankTwoPolar.Form W)
    (P : RankTwoPolar.Form T) (hP : ∀ x y, P x y = B (π x) (π y))
    (hs : Function.Surjective (π.comp ℓ.ker.subtype)) :
    (QuadraticDivisors.restrictPolar P ℓ).ker.index = B.ker.index := by
  have hk : (QuadraticDivisors.restrictPolar P ℓ).ker = B.ker.comap (π.comp ℓ.ker.subtype) := by
    ext x
    change ((QuadraticDivisors.restrictPolar P ℓ) x = 0) ↔ B (π x.val)=0
    constructor
    · intro h
      ext y
      obtain ⟨z,hz⟩ := hs y
      change π z.val=y at hz
      have hz' := DFunLike.congr_fun h z
      change P x.val z.val=0 at hz'
      rw [hP,hz] at hz'
      exact hz'
    · intro h
      ext y
      change P x.val y.val=0
      rw [hP,h]
      rfl
  rw [hk,AddSubgroup.index_comap_of_surjective B.ker hs]

theorem carrier_chart [Module Bit T] (g : T → Bit) (hg : degree 3 g)
    (hlo : Fintype.card T < 8*weight g) (hhi : 4*weight g < Fintype.card T)
    (b : T) (hJ : Fintype.card J=2) (e : W×J ≃+ T)
    (n : Nat) (hn : Fintype.card W=2^n) (hbin : ∀ y : J, y+y=0)
    (hz : ∀ x, g (b+e (x,0))=0) : QuadraticCarrier g := by
  classical
  obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [hJ])
  have hj' : j≠0 := by simpa using hj
  have huniv : (Finset.univ : Finset J) = {0,j} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hJ,Finset.card_pair (Ne.symm hj')]
  have casesJ (y : J) : y=0 ∨ y=j := by
    have H := Finset.mem_univ y
    rw [huniv] at H
    simpa only [Finset.mem_insert,Finset.mem_singleton] using H
  let sel : J →+ Bit :=
    { toFun := fun y => if y=0 then 0 else 1
      map_zero' := ite_eq_left rfl
      map_add' := by
        intro y z
        rcases casesJ y with hy|hy <;> rcases casesJ z with hz|hz <;>
          rw [hy,hz] <;> simp [hj',hbin j,show (1:Bit)+1=0 by decide] }
  have hsel : sel j=1 := ite_eq_right hj'
  let f (x : W×J) := g (b+e x)
  have hf : degree 3 f := degree_affine_pull 3 hg e.toAddMonoidHom b
  let q (x : W) := f (x,j)
  have hq : degree 2 q := by
    have h := slice_degree_two hf (AddMonoidHom.inl W J) 0
      (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hz x) (0,j)
    change degree 2 (fun x : W => f (0+(x,0)+(0,j))) at h
    simpa only [zero_add,Prod.mk_add_mk,add_zero] using h
  have hcard : Fintype.card W * 2 = Fintype.card T := by
    simpa only [Fintype.card_prod,hJ] using Fintype.card_congr e.toEquiv
  have hw : weight q=weight g := by
    have hw : weight f = weight g := CubicCoordinates.weight_congr g
      (e.toEquiv.trans (Equiv.addLeft b))
    rw [SliceSurplus.weight_sum,huniv,Finset.sum_insert (by simpa using Ne.symm hj'),
      Finset.sum_singleton] at hw
    have hZ : weight (fun x : W => f (x,0)) = 0 := by
      simp [weight,f,hz,show (0:Bit)≠1 by decide]
    simpa only [hZ,zero_add] using hw
  let E := e.symm.toAddMonoidHom
  let π := (AddMonoidHom.fst W J).comp E
  let ℓ := sel.comp ((AddMonoidHom.snd W J).comp E)
  let R (x : W) := q (-π b+x)
  have hR : degree 2 R := degree_affine_pull 2 hq (AddMonoidHom.id W) (-π b)
  have hwR : weight R=weight g :=
    (CubicCoordinates.weight_congr q (Equiv.addLeft (-π b))).trans hw
  obtain ⟨B,hB⟩ := polar_of_degree_two hR
  have hi := CubicIndependent.exceptional_index n hn R B hB (by omega) (by omega)
  let Q (x : T) := R (π x)
  let P : RankTwoPolar.Form T :=
    { toFun := fun x => (B (π x)).comp π
      map_zero' := by ext y; simp
      map_add' := by intro x y; ext z; simp }
  have hπ (x : W) (y : J) : π (e (x,y)) = x :=
    congrArg Prod.fst (e.symm_apply_apply (x,y))
  have hℓ (x : W) (y : J) : ℓ (e (x,y)) = sel y :=
    congrArg (fun v : W×J => sel v.2) (e.symm_apply_apply (x,y))
  have hp : ∀ x y, P y x=Q (x+y)+Q x+Q y+Q 0 := by
    intro x y
    change B (π y) (π x) = R (π (x+y))+R (π x)+R (π y)+R (π 0)
    simpa only [map_add,map_zero] using hB (π x) (π y)
  have ha : ℓ≠0 := by
    intro hh
    have H := hℓ 0 j
    rw [hh,AddMonoidHom.zero_apply,hsel] at H
    exact (by decide : (0:Bit)≠1) H
  have hs : Function.Surjective (π.comp ℓ.ker.subtype) := by
    intro x
    refine ⟨⟨e (x,0),?_⟩,hπ x 0⟩
    change ℓ (e (x,0))=0
    rw [hℓ,map_zero]
  have hr := transported_rank π ℓ B P (fun _ _ => rfl) hs
  refine ⟨ℓ,ℓ b,Q,P,ha,hp,?_,by omega,?_⟩
  · intro x
    rw [hp, binary_add_self x]
    have H : ∀ a b : Bit, a+b+b+a=0 := by decide
    exact H (Q 0) (Q x)
  · intro v
    obtain ⟨⟨x,y⟩,he⟩ := e.surjective (v-b)
    have hv : v=b+e (x,y) := by rw [he,add_comm,sub_add_cancel]
    rw [hv, map_add,hℓ,← add_assoc,binary_add_self (ℓ b),zero_add]
    change f (x,y)=sel y * R (π (b+e (x,y)))
    rw [map_add,hπ]
    simp only [R,← add_assoc,neg_add_cancel,zero_add]
    rcases casesJ y with rfl|rfl
    · simpa only [map_zero,zero_mul] using hz x
    · rw [hsel,one_mul]

#print axioms carrier_chart

/-- Strictly below twice the minimum, a nonzero cubic is a minimum affine flat,
a quadratic on a carrier hyperplane, or the sum of two independent cubic products. -/
theorem low_weight_classification [Module Bit T] (g : T → Bit) (hg : degree 3 g)
    (hp : 0<weight g) (hs : 4*weight g < Fintype.card T) :
    (8*weight g=Fintype.card T ∧ CubicWeightGap.Product g) ∨ QuadraticCarrier g ∨
      DisjointProducts g := by
  classical
  rcases CubicWeightGap.gap_form g hg hp with hm | hw
  · exact Or.inl hm
  right
  have hlo : Fintype.card T < 8*weight g := by have hc := Fintype.card_pos (α := T); omega
  have hz : ∃ x, g x=0 := by
    by_contra! H
    have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
    have h1 (x : T) : g x=1 := (hb _).resolve_left (H x)
    have he : weight g=Fintype.card T := by simp [weight,h1]
    omega
  obtain ⟨b,H,J,hHJ,hB,hcard,hMax⟩ := CubicCoordinates.maximal_complement_small g hg hz hs
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : Fintype H := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let e := H.prodEquivOfIsCompl J hHJ
  have hZ (x : H) : g (b+e (x,0))=0 := by
    rw [Submodule.coe_prodEquivOfIsCompl']
    simpa using hB x
  have hH : Fintype.card H=2^(Module.finrank Bit H) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := H))
  have hJ : Fintype.card J=2^(Module.finrank Bit J) := by
    simpa only [ZMod.card] using (Module.card_eq_pow_finrank (K := Bit) (V := J))
  have hcard' : Fintype.card J≤4 := by rwa [← Nat.card_eq_fintype_card]
  have hFin : Module.finrank Bit J≤2 := by
    by_contra! H
    have he : 2^3≤(2:Nat)^(Module.finrank Bit J) :=
      pow_le_pow_right₀ (by decide) (by omega)
    rw [← hJ] at he
    omega
  have hjc : Fintype.card J=1 ∨ Fintype.card J=2 ∨ Fintype.card J=4 := by
    have h : Module.finrank Bit J=0 ∨ Module.finrank Bit J=1 ∨ Module.finrank Bit J=2 := by omega
    rcases h with h|h|h <;> rw [hJ,h] <;> decide
  rcases hjc with hj|hj|hj
  · have hj' := Fintype.card_le_one_iff_subsingleton.mp hj.le
    obtain ⟨y,hy⟩ : ∃ y, g y = 1 := by
      unfold weight at hp
      obtain ⟨y,hy⟩ := Finset.card_pos.mp hp
      exact ⟨y,(Finset.mem_filter.mp hy).2⟩
    obtain ⟨⟨x,z⟩,hx⟩ := e.surjective (y-b)
    have hev : y=b+e (x,z) := by rw [hx,add_comm,sub_add_cancel]
    rw [hev,hj'.elim z 0,hZ] at hy
    exact ((by decide : (0:Bit)≠1) hy).elim
  · exact Or.inl (carrier_chart g hg hlo hs b hj e.toAddEquiv _ hH binary_add_self hZ)
  · exact Or.inr (disjoint_chart g hg hs b hj e.toAddEquiv _ hH binary_add_self binary_add_self hZ hMax)

#print axioms low_weight_classification

end Zaremsky.CubicNormalForm
