import ZaremskyAffineSection

namespace Zaremsky.QuinticHyperplane
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.CubicSlices Zaremsky.CubicNormalForm
open Zaremsky.QuinticFlatObstructions Zaremsky.AffineSection
open Zaremsky.CubicContractions Zaremsky.QuarticTwoFlats

/-- The unresolved hyperplane branch has a quadratic restriction to a
codimension-three affine flat. Its support on that flat is the entire odd mask. -/
structure QuadraticShape (F : Word → Int) where
  H : Type
  [groupH : AddCommGroup H]
  [finiteH : Fintype H]
  incl : H →+ V
  inj : Function.Injective incl
  b : V
  q : H → Bit
  hcard : Fintype.card H=2048
  hquad : QuadraticPolar.hasPolar q
  hmask : ∀ x, oddMask F (b+incl x)=q x
  hweight : 512≤weight q ∧ weight q<1024
  hout : ∀ v, (¬ ∃ x, v=b+incl x) → oddMask F v=0

attribute [instance] QuadraticShape.groupH QuadraticShape.finiteH

private theorem trip_product (x : Trip) (A B C : Bit) :
    (if x=(1-A,1-B,1-C) then 1 else 0) =
      (A+x.1)*(B+x.2.1)*(C+x.2.2) := by
  revert x A B C
  decide

private theorem translate_polar {T : Type*} [AddCommGroup T] (Q : T → Bit)
    (B : RankTwoPolar.Form T) (hB : ∀ x y, B y x = Q (x+y)+Q x+Q y+Q 0)
    (b x y : T) : B y x = Q (b+(x+y))+Q (b+x)+Q (b+y)+Q b := by
  have h := hB (b+x) y
  have hb := hB b y
  rw [map_add,add_assoc] at h
  calc
    B y x = B y b + B y x + B y b := by
      rw [add_comm (B y b) (B y x),add_assoc,binary_add_self,add_zero]
    _ = _ := by
      rw [h,hb,add_assoc b x y]
      have hh (p q r s t u : Bit) :
          p+q+(r+s)+(t+u+r+s)=p+q+t+u := by revert p q r s t u; decide
      exact hh _ _ _ _ _ _


/-- If the step-64 mask is contained in a hyperplane, the only surviving
low-weight geometry is a quadratic on an eleven-dimensional carrier. -/
theorem reduce (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpos : ∀ a∈labels, 0≤walsh F a) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hd : degree 5 (oddMask F)) (hw : 512≤weight (oddMask F) ∧ weight (oddMask F)<1024)
    (ℓ : V →+ Bit) (a : Bit) (hl : ℓ≠0) (hs : ∀ x, oddMask F x=1 → ℓ x=a) :
    Nonempty (QuadraticShape F) := by
  classical
  let : Fintype ℓ.ker := Fintype.ofFinite _
  let : Module Bit ℓ.ker := inferInstanceAs (Module Bit (CubicCoordinates.linearize ℓ.ker))
  obtain ⟨E,b,q,hq,hmask,hwt⟩ := section_form 4 (oddMask F) hd ℓ a hl hs
  have hcard : Fintype.card ℓ.ker=8192 := by
    have h := ker_half ℓ hl
    rw [←Nat.card_eq_fintype_card (α:=V),AffineFibers.ambient_card,
      Nat.card_eq_fintype_card (α:=ℓ.ker)] at h
    omega
  rcases QuarticClassification.support_or_flats q hq (by omega) (by omega) with hs₂|hflat
  · obtain ⟨ℓ₂,a₂,hl₂,hs₂⟩ := hs₂
    let : Fintype ℓ₂.ker := Fintype.ofFinite _
    let : Module Bit ℓ₂.ker := inferInstanceAs (Module Bit (CubicCoordinates.linearize ℓ₂.ker))
    obtain ⟨E₂,b₂,r,hr,hrEq,hrW⟩ := section_form 3 q hq ℓ₂ a₂ hl₂ hs₂
    have hcard₂ : Fintype.card ℓ₂.ker=4096 := by
      have h := ker_half ℓ₂ hl₂
      rw [hcard,Nat.card_eq_fintype_card] at h
      omega
    let E₃ : ℓ₂.ker×(Bit×Bit) ≃+ V :=
      (AddEquiv.prodAssoc.symm.trans (AddEquiv.prodCongr E₂ (AddEquiv.refl Bit))).trans E
    let b₃ := b+E (b₂,0)
    have h₃ (x : ℓ₂.ker) (s t : Bit) : oddMask F (b₃+E₃ (x,(s,t)))=t*(s*r x) := by
      change oddMask F (b+E (b₂,0)+E (E₂ (x,s),t))=_
      rw [add_assoc,←map_add,Prod.mk_add_mk,zero_add,hmask,hrEq]
    rcases low_weight_classification r hr (by omega) (by omega) with hmin|hquad|htwo
    · exfalso
      obtain ⟨u,v,z,A,B,C,hs,hprod⟩ := hmin.2
      apply QuinticSelectors.flat_impossible F E₃ b₃ (1,1) (coords u v z)
        (1-A,1-B,1-C) hs (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide)
        h0 hpos hpar hcap
      intro x hx
      rw [h₃,one_mul,one_mul,hprod]
      exact (trip_product (coords u v z x) A B C).symm.trans (ite_eq_left hx)
    · obtain ⟨ℓ₃,A,Q,B,hℓ,hB,_,_,hQ⟩ := hquad
      let : Fintype ℓ₃.ker := Fintype.ofFinite _
      have hsel (x : ℓ₂.ker) (hx : r x=1) : ℓ₃ x=1-A := by
        rw [hQ] at hx
        have hb : ∀ a t z : Bit, (a+t)*z=1 → t=1-a := by decide
        exact hb _ _ _ hx
      obtain ⟨z,hz⟩ := AffineSection.surjective_bit ℓ₃ hℓ (1-A)
      let incl : ℓ₃.ker →+ V :=
        (E₃.toAddMonoidHom.comp (AddMonoidHom.inl ℓ₂.ker (Bit×Bit))).comp ℓ₃.ker.subtype
      have hi : Function.Injective incl := fun x y h => Subtype.ext (congrArg Prod.fst (E₃.injective h))
      let c := b₃+E₃ (z,(1,1))
      let R (x : ℓ₃.ker) := Q (z+x.val)
      have hR (x : ℓ₃.ker) : r (z+x.val)=R x := by
        rw [hQ,map_add,hz,show ℓ₃ x.val=0 from x.property,add_zero]
        have hh : A+(1-A)=1 := by ring
        rw [hh,one_mul]
      have hcard₃ : Fintype.card ℓ₃.ker=2048 := by
        have h := ker_half ℓ₃ hℓ
        rw [hcard₂,Nat.card_eq_fintype_card] at h
        omega
      have hRwt : weight R=weight r := by
        unfold weight
        apply Finset.card_bij (fun x _ => z+x.val)
        · intro x hx
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
          rwa [hR]
        · intro x _ y _ he
          exact Subtype.ext (add_left_cancel he)
        · intro x hx
          simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx
          let y : ℓ₃.ker := ⟨x-z,by change ℓ₃ (x-z)=0; rw [map_sub,hsel x hx,hz,sub_self]⟩
          have hy : z+y.val=x := by change z+(x-z)=x; rw [add_comm,sub_add_cancel]
          exact ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [←hR,hy,hx]⟩,hy⟩
      refine ⟨{
        H := ℓ₃.ker
        incl := incl
        inj := hi
        b := c
        q := R
        hcard := hcard₃
        hquad := ?_
        hmask := ?_
        hweight := by omega
        hout := ?_ }⟩
      · refine ⟨QuadraticDivisors.restrictPolar B ℓ₃,?_⟩
        intro x y
        simpa only [QuadraticDivisors.restrictPolar,AddMonoidHom.coe_mk,ZeroHom.coe_mk,
          AddMonoidHom.comp_apply,AddSubgroup.subtype_apply,AddSubgroup.coe_add,
          AddSubgroup.coe_zero,R,add_zero] using translate_polar Q B hB z x.val y.val
      · intro x
        change oddMask F (b₃+E₃ (z,(1,1))+E₃ (x.val,0))=R x
        rw [add_assoc,←map_add,Prod.mk_add_mk,add_zero,h₃,one_mul,one_mul,hR]
      · intro x hx
        obtain ⟨⟨y,s,t⟩,he⟩ := E₃.surjective (x-b₃)
        have hx' : x=b₃+E₃ (y,(s,t)) := by rw [he,add_comm,sub_add_cancel]
        have hbit : ∀ s : Bit,s=0 ∨ s=1 := by decide
        refine (hbit _).resolve_right (fun hg => hx ?_)
        rw [hx',h₃] at hg
        have hBits : ∀ t s r : Bit, t*(s*r)=1 → t=1 ∧ s=1 ∧ r=1 := by decide
        obtain ⟨ht,hs,hr⟩ := hBits t s (r y) hg
        let u : ℓ₃.ker := ⟨y-z,by change ℓ₃ (y-z)=0; rw [map_sub,hsel y hr,hz,sub_self]⟩
        refine ⟨u,?_⟩
        rw [hx',hs,ht]
        change b₃+E₃ (y,(1,1))=b₃+E₃ (z,(1,1))+E₃ (y-z,0)
        have hsum : E₃ (z,(1,1))+E₃ (y-z,0)=E₃ (y,(1,1)) := by
          rw [←map_add,Prod.mk_add_mk,add_zero,add_comm z,sub_add_cancel]
        exact ((add_assoc b₃ _ _).trans (congrArg (b₃+·) hsum)).symm
    · exfalso
      obtain ⟨u,v,z,u',v',z',A,B,C,D,G,H,hs,hprod⟩ := htwo
      apply QuinticSelectors.two_flat_impossible F E₃ b₃ (1,1) (coords u v z)
        (coords u' v' z') (1-A,1-B,1-C) (1-D,1-G,1-H) hs
        (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide)
        (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide)
        (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide) h0 hpos hpar
      intro x hx
      rw [h₃,one_mul,one_mul,hprod]
      change ((A+(coords u v z x).1)*(B+(coords u v z x).2.1)*(C+(coords u v z x).2.2))+
        ((D+(coords u' v' z' x).1)*(G+(coords u' v' z' x).2.1)*(H+(coords u' v' z' x).2.2))=1
      rw [←trip_product (coords u v z x),←trip_product (coords u' v' z' x)]
      by_cases h : coords u v z x=(1-A,1-B,1-C)
      · rw [ite_eq_left h,ite_eq_right (hx.mp h),add_zero]
      · have h' : coords u' v' z' x=(1-D,1-G,1-H) := Classical.byContradiction (fun he => h (hx.mpr he))
        rw [ite_eq_right h,ite_eq_left h',zero_add]
  · exfalso
    obtain ⟨M,P,Q,hs,hf⟩ := hflat
    let A := (AddMonoidHom.fst Quadruple Quadruple).comp M
    let B := (AddMonoidHom.snd Quadruple Quadruple).comp M
    have hAB : Function.Surjective (A.prod B) := hs
    apply QuinticSelectors.two_flat_impossible F E b 1 A B P Q hAB
      (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide)
      (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide)
      (by rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]; decide)
      h0 hpos hpar
    intro x hx
    rw [hmask,one_mul,hf]
    change (if A x=P then 1 else 0)+(if B x=Q then 1 else 0)=1
    by_cases h : A x=P
    · rw [ite_eq_left h,ite_eq_right (hx.mp h),add_zero]
    · have h' : B x=Q := Classical.byContradiction (fun he => h (hx.mpr he))
      rw [ite_eq_right h,ite_eq_left h',zero_add]

#print axioms reduce
end Zaremsky.QuinticHyperplane
