import ZaremskyEighthResidual

namespace Zaremsky.EighthRankFourCorrection
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.DiagonalFour Zaremsky.TailContainer
open Zaremsky.MaskChart Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.EighthPhysical Zaremsky.EighthAnnihilator Zaremsky.EighthResidual
open Zaremsky.QuadraticWeight Zaremsky.ThirtyTwoReduction Zaremsky.WalshDual
open Zaremsky.QuadraticMaskSpectrum

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

private theorem scalar_even (a j : Int) (z : Nat)
    (h : 4096*a=1024*(12-2*(z:Int))+j) (hj : j=0 ∨ j=4096 ∨ j= -4096) :
    2∣z := by rcases hj with h'|h'|h' <;> omega

private theorem scalar_parity_zero (a j : Int) (z : Nat)
    (h : 4096*a=1024*(12-2*(z:Int))+j) (hj : j=0) :
    a%2=((12-2*(z:Int))/4+0)%2 := by omega

private theorem scalar_parity_on (a j : Int) (z : Nat)
    (h : 4096*a=1024*(12-2*(z:Int))+j) (hj : j=4096 ∨ j= -4096) :
    a%2=((12-2*(z:Int))/4+1)%2 := by rcases hj with hh|hh <;> omega

/-- The integral remainder in the rank-four quadratic correction
uses twelve quarter slots. Their even code cannot distinguish all
4096 tests in the correction subspace, so bent parity would have
a nonzero period. No general small-diagonal theorem is required. -/
theorem bias_sixteen_impossible (F : Word→Int) (C : Chart F (8*256) 16 2)
    (hq : QuadraticPolar.hasPolar C.q) (hb : GeneralCarrierSpectrum.bias C=16)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : False := by
  classical
  have hdiv := ExcludeFour.raw_divisible_2048 F h0 hpar hcap hpos
  obtain ⟨B,hB⟩ := hq
  let Q : V→ₗ[Bit] (B.ker→Bit) := {
    toFun := fun x y=>linear x (C.incl y.val)
    map_add' := fun x y=>by funext a; simp
    map_smul' := fun c x=>by funext a; simp }
  let H := LinearMap.ker Q
  let : Fintype H := Fintype.ofFinite H
  have hS (x : V) : encode x∈support C ↔ Q x=0 := by
    rw [CarrierSixteen.support_iff C B hB (encode x)]
    constructor
    · intro h
      funext t
      exact DFunLike.congr_fun h t
    · intro h
      ext t
      exact congrFun h t
  have hSC : (support C).card=4096 := by
    have h := support_energy C ⟨B,hB⟩
    rw [hb] at h
    generalize (support C).card = m at h ⊢
    norm_num at h
    omega
  let e : H ≃ {x // x∈support C} :=
    { toFun := fun x=>⟨encode x.val,(hS _).mpr x.property⟩
      invFun := fun x=>⟨wordEquiv.symm x.val,(hS _).mp (by
        change wordEquiv (wordEquiv.symm x.val)∈support C
        rw [wordEquiv.apply_symm_apply]
        exact x.property)⟩
      left_inv := fun x=>Subtype.ext (wordEquiv.symm_apply_apply x.val)
      right_inv := fun x=>Subtype.ext (wordEquiv.apply_symm_apply x.val) }
  have hH : Fintype.card H=4096 := by rw [Fintype.card_congr e,Fintype.card_coe,hSC]
  have hHdim : Module.finrank Bit H=12 := by
    have hf := Module.card_eq_pow_finrank (K:=Bit) (V:=H)
    rw [hH,ZMod.card] at hf
    exact (Nat.pow_right_injective (by decide : 1<(2:Nat))) hf.symm
  have hJ (x : V) :
      if Q x=0 then J C (encode x).val=4096 ∨ J C (encode x).val= -4096
      else J C (encode x).val=0 := by
    by_cases h : Q x=0
    · rw [ite_eq_left h]
      have hh := walsh_square C ⟨B,hB⟩ (encode x)
      rw [ite_eq_left ((hS _).mpr h),hb] at hh
      have he : (walsh (P C) (encode x).val-16)*(walsh (P C) (encode x).val+16)=0 := by
        linear_combination hh
      unfold J
      rcases mul_eq_zero.mp he with hh|hh <;> omega
    · rw [ite_eq_right h]
      exact J_off C ⟨B,hB⟩ (encode x) (fun hh=>h ((hS _).mp hh))
  have hm : residual F=12 := by
    have hr := L0 C h0
    rw [hb] at hr
    have H := remainder_value F C hpos hdiv 0
    rw [encode_zero,map_zero] at H
    have hZ : weight (0:Slots F→Bit)=0 := by simp [weight]
    rw [hZ] at H
    change L C FlatRemoval.origin=12288 at hr
    omega
  let z (x : V) := weight (read F 0 x)
  have hVal (x : V) : 4096*G C (encode x).val =
      1024*(12-2*(z x:Int))+J C (encode x).val := by
    rw [decomp,remainder_value F C hpos hdiv,hm]
    rfl
  have hEven (x : V) : 2∣z x := by
    apply scalar_even _ _ _ (hVal x)
    have h := hJ x
    by_cases hh : Q x=0
    · rw [ite_eq_left hh] at h
      exact Or.inr h
    · rw [ite_eq_right hh] at h
      exact Or.inl h
  have hParity (x : V) : w (encode x).val%2 =
      (((12-2*(z x:Int))/4)+(if Q x=0 then 1 else 0))%2 := by
    have hp := parity C hpar _ (encode x).property
    have h := hJ x
    rw [←hp]
    by_cases hh : Q x=0
    · rw [ite_eq_left hh] at h ⊢
      exact scalar_parity_on _ _ _ (hVal x) h
    · rw [ite_eq_right hh] at h ⊢
      exact scalar_parity_zero _ _ _ (hVal x) h
  let g : H→ₗ[Bit] ↥(LinearMap.ker (charge F)) := {
    toFun := fun t=>⟨read F 0 t.val,even_charge F _ (hEven t.val)⟩
    map_add' := fun x y=>Subtype.ext ((read F 0).map_add x.val y.val)
    map_smul' := fun c x=>Subtype.ext ((read F 0).map_smul c x.val) }
  have no_kernel (t : H) (ht : read F 0 t.val=0) : t.val=0 := by
    by_cases h0 : t.val=0
    · exact h0
    exfalso
    let a := encode t.val
    have ha : a.val≠FlatRemoval.origin := fun he=>h0 (encode_inj (Subtype.ext (he.trans encode_zero.symm)))
    apply bent_no_period a.val a.property (ExtendedBoundaryCorrection.bits_pos a ha)
    intro y hy
    let b : Label := ⟨y,hy⟩
    obtain ⟨x,hx⟩ := encode_surj b
    have hv : (encode x).val=y := congrArg Subtype.val hx
    have hper : w (encode (x+t.val)).val%2=w (encode x).val%2 := by
      have hQ : Q (x+t.val)=Q x := by
        rw [map_add,show Q t.val=0 from t.property,add_zero]
      have hZ : z (x+t.val)=z x := by
        unfold z
        rw [map_add,ht,add_zero]
      rw [hParity,hParity x,hZ,hQ]
    have H : (encode (x+t.val)).val=xorWord y a.val := by rw [encode_add,hv]
    rw [H,hv] at hper
    unfold parityPhase
    rw [hper]
  have hI : Function.Injective g := by
    intro x y h
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply no_kernel (x-y)
    have hp : read F 0 x.val=read F 0 y.val := congrArg Subtype.val h
    exact ((read F 0).toAddMonoidHom.map_sub x.val y.val).trans (sub_eq_zero.mpr hp)
  have hDim := LinearMap.finrank_le_finrank_of_injective (f:=g) hI
  have hSlots := rank_even F (by omega)
  omega

theorem remaining (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%4096=0) ∨ Nonempty (FlatWitness F 16) := by
  rcases EighthRankSix.remaining F h0 hp hc hpos with h|h|⟨C,hQ,hB⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (bias_sixteen_impossible F C hQ hB h0 hp hc hpos).elim

#print axioms bias_sixteen_impossible
#print axioms remaining
end Zaremsky.EighthRankFourCorrection
