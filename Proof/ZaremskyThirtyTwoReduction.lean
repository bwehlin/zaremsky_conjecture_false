import ZaremskyCarrierThirtyTwo

namespace Zaremsky.ThirtyTwoReduction
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.QuadraticWalsh Zaremsky.MaskChart Zaremsky.MaskFlatExclusion
open Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.TwoFlatObstruction Zaremsky.VolumeForms Zaremsky.GeneralSliceSurplus
open Zaremsky.CubicSlices Zaremsky.CubicNormalForm Zaremsky.CubicContractions

structure FlatWitness (F : Word→Int) (m : Nat) where
  H : Type
  [group : AddCommGroup H]
  [finite : Fintype H]
  A : IndexedFlat H
  card : Nat.card H=m
  dominates : ∀ a∈labels, walsh (physical A) a≤walsh F a

attribute [instance] FlatWitness.group FlatWitness.finite

variable {F : Word→Int} {k : Int} {m r : Nat}
noncomputable section
local instance {H U : Type} [AddCommGroup H] [AddCommGroup U] [Fintype H]
    (A : H→+U) : Fintype A.ker := Fintype.ofFinite _

theorem from_product (C : Chart F k m r) (hk : 0<k)
    (hkm : k*(m:Int)=32768) (hp : ∀ a∈labels,0≤walsh F a)
    (hshape : IsProduct r C.q) : Nonempty (FlatWitness F m) := by
  classical
  obtain ⟨A,p,hA,he⟩ := hshape
  obtain ⟨b,hb⟩ := hA (fun i => 1-p i)
  let X := flat C A b
  have hc : Nat.card A.ker=m := by
    have h := A.ker.card_mul_index
    rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hA,AddSubgroup.card_top,
      Nat.card_eq_fintype_card (α:=Cube r),Fintype.card_pi_const,ZMod.card,
      Nat.card_eq_fintype_card (α:=C.H),C.card,Nat.mul_comm (2^r) m] at h
    exact Nat.eq_of_mul_eq_mul_right (by positivity) h
  have hraw (a : Label) := raw_indicator X k (by rw [←Nat.card_eq_fintype_card,hc]; exact hkm) a
  have hdom (a : Word) (ha : a∈labels) : walsh (physical X) a≤walsh F a := by
    let x : Label := ⟨a,ha⟩
    change walsh (physical X) x.val≤walsh F x.val
    rw [hraw x]
    by_cases hx : x∈points X
    · rw [ite_eq_left hx]
      obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj x
      rw [←hv] at hx ⊢
      obtain ⟨s,hs,hs'⟩ := (mem_flat C A b v).mp hx
      rw [←hs]
      apply MaskChart.cost F k hk hp
      rw [C.eval,he,PureTop.product_indicator,hs',hb,ite_eq_left rfl]
    · rw [ite_eq_right hx]
      exact hp _ ha
  exact ⟨{
    H := A.ker
    A := X
    card := hc
    dominates := hdom }⟩

private def trip : Trip ≃+ Cube 3 where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv x := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

private theorem cube_product (A B C : Bit) (x : Trip) :
    LeadingForms.affineProduct ![A,B,C] (trip x)=(A+x.1)*(B+x.2.1)*(C+x.2.2) := by
  simp [LeadingForms.affineProduct,trip,Fin.prod_univ_succ,mul_assoc]
  rfl

private theorem translate_polar {T : Type*} [AddCommGroup T] (Q : T→Bit)
    (P : RankTwoPolar.Form T) (hP : ∀ x y,P y x=Q (x+y)+Q x+Q y+Q 0)
    (b x y : T) : P y x=Q (b+(x+y))+Q (b+x)+Q (b+y)+Q b := by
  have h := hP (b+x) y
  have hb := hP b y
  rw [map_add,add_assoc] at h
  calc
    P y x = P y b+P y x+P y b := by
      rw [add_comm (P y b) (P y x),add_assoc,binary_add_self,add_zero]
    _ = _ := by
      rw [h,hb,add_assoc b x y]
      exact (by decide : ∀ p q r s t u : Bit,p+q+(r+s)+(t+u+r+s)=p+q+t+u) _ _ _ _ _ _

private theorem bound_strict {r : Nat} (hr : 1≤r) (C : Chart F k m r) :
    2^(r-1)*weight C.q<Fintype.card C.H := by
  have hp : (2:Nat)^r=(2^(r-1))*2 := by
    conv_lhs => rw [show r=(r-1)+1 by omega]
    rw [pow_succ]
  rw [C.card,hp,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left C.hweight.2 (by positivity)

/-- A strict mask is reduced to a dominated minimum flat or a quadratic carrier. -/
theorem quadratic_or_flat (hk : 0<k) (hkm : k*(m:Int)=32768)
    (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a)
    (r : Nat) (hr : 3≤r) : ∀ _C : Chart F k m r,
      Nonempty (FlatWitness F m) ∨ ∃ D : Chart F k m 2, QuadraticPolar.hasPolar D.q := by
  classical
  induction r,hr using Nat.le_induction with
  | base =>
    intro C
    have hpos' : 0<weight C.q := by have h := C.hweight; omega
    have hsmall := bound_strict (by decide) C
    change 4*weight C.q<Fintype.card C.H at hsmall
    rcases low_weight_classification _ C.degree hpos' hsmall with hlo|hquad|hflats
    · left
      have hG := PureTop.gap_at_least_three 3 (by decide) C.q C.degree hpos'
      have hC : 0<Fintype.card C.H := Fintype.card_pos
      exact from_product C hk hkm hpos
        ((hG.resolve_right (by have := hlo.1; omega)).2)
    · obtain ⟨ℓ,A,Q,B,hl,hB,_,_,he⟩ := hquad
      have hs (x : C.H) (hx : C.q x=1) : ℓ x=1-A := by
        rw [he] at hx
        exact (by decide : ∀ a t z : Bit,(a+t)*z=1 → t=1-a) _ _ _ hx
      obtain ⟨c,hc⟩ := AffineSection.surjective_bit ℓ hl (1-A)
      obtain ⟨D,E,hD⟩ := restrict C ℓ (1-A) hl hs c hc
      have hE (x : D.H) : D.q x=Q (c+(E x).val) := by
        rw [hD,he,map_add,hc,show ℓ (E x).val=0 from (E x).property,add_zero]
        rw [show A+(1-A)=1 by ring,one_mul]
      let P := QuadraticDivisors.restrictPolar B ℓ
      let R : RankTwoPolar.Form D.H :=
        { toFun := fun x => (P (E x)).comp E.toAddMonoidHom
          map_zero' := by ext x; simp
          map_add' := by intro x y; ext z; simp }
      right
      refine ⟨D,R,?_⟩
      intro x y
      simp only [hE,map_add,AddEquiv.map_zero,AddSubgroup.coe_add,AddSubgroup.coe_zero,add_zero]
      exact translate_polar Q B hB c (E x).val (E y).val
    · exfalso
      obtain ⟨a,b,c,d,e,g,A,B,C',D,E,G,hs,he⟩ := hflats
      let U := trip.toAddMonoidHom.comp (coords a b c)
      let V' := trip.toAddMonoidHom.comp (coords d e g)
      have hSurj : Function.Surjective (U.prod V') := by
        rintro ⟨u,v⟩
        obtain ⟨x,hx⟩ := hs (trip.symm u,trip.symm v)
        refine ⟨x,Prod.ext ?_ ?_⟩
        · change trip (coords a b c x)=u
          have h : coords a b c x=trip.symm u := congrArg Prod.fst hx
          rw [h,trip.apply_symm_apply]
        · change trip (coords d e g x)=v
          have h : coords d e g x=trip.symm v := congrArg Prod.snd hx
          rw [h,trip.apply_symm_apply]
      refine MaskFlatExclusion.two C (by decide) hk hkm h0 hpos hpar
        ⟨U,V',fun i=>1-(![A,B,C'] : Cube 3) i,fun i=>1-(![D,E,G] : Cube 3) i,hSurj,?_⟩
      intro x
      rw [he]
      have hU := cube_product A B C' (coords a b c x)
      have hV := cube_product D E G (coords d e g x)
      change LeadingForms.affineProduct ![A,B,C'] (U x)= (A+a x)*(B+b x)*(C'+c x) at hU
      change LeadingForms.affineProduct ![D,E,G] (V' x)= (D+d x)*(E+e x)*(G+g x) at hV
      rw [←hU,←hV,PureTop.product_indicator,PureTop.product_indicator]
  | succ r hr ih =>
    intro C
    have hp : 0<weight C.q := by have h := C.hweight; omega
    rcases StrictMaskClassification.classify (r+1) (by omega) C.q C.degree hp
      (bound_strict (by omega) C) with h|h
    · obtain ⟨ℓ,a,hl,hs⟩ := h
      obtain ⟨z,hz⟩ := AffineSection.surjective_bit ℓ hl a
      obtain ⟨D,_,_⟩ := restrict C ℓ a hl hs z hz
      exact ih D
    · exact (MaskFlatExclusion.two C (by omega) hk hkm h0 hpos hpar h).elim

theorem from_quadratic (C : Chart F (8*64) 64 2) (hq : QuadraticPolar.hasPolar C.q)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a) : Nonempty (FlatWitness F 64) := by
  classical
  have hb := CarrierThirtyTwo.only_maximum C hq h0 hpar hpos
  obtain ⟨B,hB⟩ := hq
  have hm : 4*weight C.q=Fintype.card C.H := by
    have H := bias_eq C.q
    change GeneralCarrierSpectrum.bias C=_ at H
    rw [hb,C.card] at H
    rw [C.card]
    norm_num at H ⊢
    omega
  obtain ⟨a,_,ha,hidx⟩ := min_coset C.q B hB hm
  let A := MaskFlatExclusion.flat C B a
  have hc : Nat.card B.ker=64 := by
    have h := B.ker.card_mul_index
    rw [hidx,Nat.card_eq_fintype_card (α:=C.H),C.card] at h
    change Nat.card B.ker*4=256 at h
    omega
  have hdom (w : Word) (hw : w∈labels) : walsh (physical A) w≤walsh F w := by
    let l : Label := ⟨w,hw⟩
    change walsh (physical A) l.val≤walsh F l.val
    rw [raw_indicator A 512 (by rw [←Nat.card_eq_fintype_card,hc]; decide)]
    by_cases hl : l∈points A
    · rw [ite_eq_left hl]
      obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj l
      rw [←hv] at hl ⊢
      obtain ⟨y,hy,hby⟩ := (mem_flat C B a v).mp hl
      have h : y-a∈B.ker := by change B (y-a)=0; rw [map_sub,hby,sub_self]
      rw [←hy]
      apply MaskChart.cost F 512 (by decide) hpos
      change mask F (8*64) (C.b+C.incl y)=1
      rw [C.eval]
      exact (ha y).mpr h
    · rw [ite_eq_right hl]
      exact hpos w hw
  exact ⟨{H:=B.ker,A:=A,card:=hc,dominates:=hdom}⟩

/-- A genuine denominator-32 candidate forces a dominated 64-point
mass-two flat. The low-weight shape and every other quadratic bias
have been discharged. -/
theorem candidate (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%1024=0) ∨ Nonempty (FlatWitness F 64) := by
  rcases IntermediateMasks.low_weight_step F 5 (by decide) h0 hpar hcap hpos
    (ExcludeSevenSix.raw_divisible_512 F h0 hpar hcap hpos) with h|⟨hd,hlo,hhi⟩
  · exact Or.inl h
  right
  let C : Chart F (8*64) 64 8 := {
    H := V
    incl := AddMonoidHom.id V
    injective := Function.injective_id
    b := 0
    q := mask F 512
    card := by rw [←Nat.card_eq_fintype_card,AffineFibers.ambient_card]; decide
    degree := hd
    hweight := by rw [ExcludeSevenSix.weight_mask]; exact ⟨hlo,hhi⟩
    eval := fun x => by simp
    off := fun x h => (h ⟨x,by simp⟩).elim }
  rcases quadratic_or_flat (k:=8*64) (m:=64) (by decide) (by decide)
      h0 hpar hpos 8 (by decide) C with h|⟨D,hq⟩
  · exact h
  · exact from_quadratic D hq h0 hpar hpos

#print axioms candidate
end
end Zaremsky.ThirtyTwoReduction
