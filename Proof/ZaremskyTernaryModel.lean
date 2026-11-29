import ZaremskyTernarySamples

namespace Zaremsky.TernaryModel
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.FlatRemoval
open Zaremsky.AffineBaseline Zaremsky.RecoveryCandidate Zaremsky.ResidualSamples
open Zaremsky.TernarySamples Zaremsky.EighthSignLaw Zaremsky.TailContainer
open Zaremsky.CubicNormalForm Zaremsky.FlatOutsideRecovery

abbrev T := ZMod 3

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- Exact abstract data supplied by a dominated rank-four flat. -/
structure Model (G R : Type*) [AddCommGroup G] [Module Bit G] [Fintype G]
    [DecidableEq G] [Fintype R] where
  v : Index→G
  t : Index→T
  Y : R→Index→T
  countG : Fintype.card G=16
  countR : Fintype.card R=16
  spans : Submodule.span Bit (Set.range v)=⊤
  sum_v : (∑ i,v i)=0
  recover : ∀ i,v i≠0 → 4≤(rep v i).card ∧ (rep v i).card≤6
  tsq : ∀ i,t i*t i=1
  ysq : ∀ r i,Y r i*Y r i=1
  first : ∀ i,(∑ r,Y r i)=1+(if v i=0 then t i else 0)
  third : ∀ i j k,i≠j → i≠k → j≠k →
    (∑ r,Y r i*Y r j*Y r k)=if v k=v i+v j then t i*t j*t k else 0
  independent_pair : ∀ i j,i≠j → ∀ s : T,s*s=1 → ¬(∀ r,Y r i=s*Y r j)

theorem equations {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G]
    [DecidableEq G] [Fintype R] (M : Model G R)
    (l : Index→T) (h : ∀ r,(∑ i,M.Y r i*l i)=0) :
    Contraction.PairEquations M.v M.t l :=
  fun i j he=>Contraction.contract M.v M.t l M.Y M.tsq M.ysq M.first M.third h i j he

noncomputable section

variable {P : Type*} [AddCommGroup P]

theorem binary_domain (A : IndexedFlat P) (p : P) : p+p=0 := by
  let v := QuadraticMaskSpectrum.wordEquiv.symm (A.shift p)
  have hV : encode v=A.shift p := QuadraticMaskSpectrum.wordEquiv.apply_symm_apply (A.shift p)
  have hAdd := encode_add v v
  rw [binary_add_self,encode_zero,hV] at hAdd
  apply A.shift_injective
  apply Subtype.ext
  rw [A.shift_add,A.shift_zero]
  exact hAdd.symm

private def action (b : Bit) (p : P) : P := if b=0 then 0 else p

private theorem bit_cases (b : Bit) : b=0 ∨ b=1 :=
  (by decide : ∀ z : Bit,z=0 ∨ z=1) b

@[instance_reducible] def flat_module (A : IndexedFlat P) : Module Bit P where
  smul := action
  one_smul := fun p=> by change action 1 p=p; simp [action]
  mul_smul := by
    intro a b p
    change action (a*b) p=action a (action b p)
    rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;> simp [action]
  smul_zero := by intro a; change action a (0:P)=0; rcases bit_cases a with rfl|rfl <;> simp [action]
  smul_add := by intro a b c; change action a (b+c)=action a b+action a c; rcases bit_cases a with rfl|rfl <;> simp [action]
  zero_smul := fun p=>by change action 0 p=0; simp [action]
  add_smul := by
    intro a b p
    change action (a+b) p=action a p+action b p
    rcases bit_cases a with rfl|rfl <;> rcases bit_cases b with rfl|rfl <;>
      simp [action,show (1:Bit)+1=0 by decide,binary_domain A]

private theorem no_period_sat (f : Word→Int) (hpar : ∀ a∈labels,f a%2=w a%2)
    (hp : ∀ a∈labels,0≤walsh f a) (u : Label) (hu : u.val≠FlatRemoval.origin)
    (b : Bool) (hb : f u.val=sgn b*f FlatRemoval.origin) : False := by
  apply bent_no_period u.val u.property (ExtendedBoundaryCorrection.bits_pos u hu)
  intro x hx
  have H := pd_saturated_translate f hp u.val u.property b hb x hx
  have ht := hpar _ (xorEquiv u ⟨x,hx⟩).property
  change f (xorWord x u.val)%2=w (xorWord x u.val)%2 at ht
  have he := hpar x hx
  have h : w (xorWord x u.val)%2=w x%2 := by
    cases b <;> simp [sgn] at H <;> omega
  unfold parityPhase
  rw [h]

private theorem no_parallel (F : Word→Int) (A : IndexedFlat P)
    (h0 : F FlatRemoval.origin=6) (hP : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hDom : ∀ a∈labels,walsh (physical A) a≤walsh F a)
    (i j : Index) (hij : i≠j) (s : T) (hs : s*s=1)
    (he : ∀ a : Slot (residue F A),(row F A a i:T)=s*(row F A a j:T)) : False := by
  classical
  let r := residue F A
  obtain ⟨hr,hpar,hpos,hdiv⟩ := residue_props F A h0 hP hDom
  let d := xorWord (generator i) (generator j)
  have hd : d∈labels := xor_mem _ _ (generator_mem i) (generator_mem j)
  have hd0 : d≠FlatRemoval.origin := by
    let z := PhysicalSubsets.argument ({i,j}:Finset Index)
    have hz : (encode z).val=d := by
      unfold z PhysicalSubsets.argument
      rw [Finset.sum_pair hij,encode_add,PolarPhysical.encode_gen,PolarPhysical.encode_gen]
    have hwt : PolarPhysical.weight z=2 := by
      unfold z
      rw [PhysicalSubsets.weight_arg,Finset.card_pair hij]
      decide
    intro h
    have hh : z=0 := encode_inj (Subtype.ext ((hz.trans h).trans encode_zero.symm))
    rw [hh] at hwt
    have hZ : PolarPhysical.weight (0:V)=0 := by simp [PolarPhysical.weight,PolarPhysical.physicalBit]
    omega
  obtain ⟨u,hu,hus⟩ : ∃ u : Int,(u=1 ∨ u= -1) ∧ (u:T)=s := by
    have ht : ∀ a : T,a*a=1 → a=1 ∨ a= -1 := by decide
    rcases ht s hs with h|h
    · exact ⟨1,Or.inl rfl,by rw [h]; decide⟩
    · exact ⟨-1,Or.inr rfl,by rw [h]; decide⟩
  have hl (a : Slot r) : row F A a i*row F A a j=u := by
    have hh := he a
    rw [←hus] at hh
    have hs₁ := literal_sign F hP hcap a.1 i
    have hs₂ := literal_sign F hP hcap a.1 j
    change row F A a i=1 ∨ row F A a i= -1 at hs₁
    change row F A a j=1 ∨ row F A a j= -1 at hs₂
    rcases hu with h|h <;> rcases hs₁ with h₁|h₁ <;> rcases hs₂ with h₂|h₂ <;>
      rw [h,h₁,h₂] at hh ⊢ <;> norm_num at hh ⊢ <;> exact (by decide : ¬((1:T)= -1)) (by first | exact hh | exact hh.symm)
  have hsum : (∑ a : Slot r,row F A a i*row F A a j)=16*u := by
    simp only [hl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sixteen_slots r hr hpos hdiv]
    rfl
  have hMult (a : Slot r) : row F A a i*row F A a j=
      (gain F i*gain F j)*χ d a.1.val := by
    have HH := chi_xorWord a.1.val (generator i) (generator j)
      ((mem_words_length (generator_mem i)).trans (mem_words_length (generator_mem j)).symm)
    change _=(gain F i*gain F j)*χ (xorWord (generator i) (generator j)) a.1.val
    rw [HH]
    unfold row rows
    ring
  simp only [hMult,←Finset.mul_sum,sum_slots_character r hpos hdiv _ hd] at hsum
  have hVal : r d=4 ∨ r d= -4 := by
    rcases hu with h|h <;> rcases gain_sign F hP hcap i with h₁|h₁ <;>
      rcases gain_sign F hP hcap j with h₂|h₂ <;> rw [h,h₁,h₂] at hsum <;> norm_num at hsum <;> omega
  change r FlatRemoval.origin=4 at hr
  rcases hVal with h|h
  · exact no_period_sat r hpar hpos ⟨d,hd⟩ hd0 false (by change r d=sgn false*r FlatRemoval.origin; rw [h,hr]; decide)
  · exact no_period_sat r hpar hpos ⟨d,hd⟩ hd0 true (by change r d=sgn true*r FlatRemoval.origin; rw [h,hr]; decide)

structure Witness where
  G : Type
  R : Type
  [group : AddCommGroup G]
  [module : Module Bit G]
  [fG : Fintype G]
  [eqG : DecidableEq G]
  [fR : Fintype R]
  model : Model G R

attribute [instance] Witness.group Witness.module Witness.fG Witness.eqG Witness.fR

private def dualEquiv (P : Type*) [AddCommGroup P] [Module Bit P] :
    (P→+Bit) ≃ Module.Dual Bit P where
  toFun := VolumeRankOne.linear
  invFun := LinearMap.toAddMonoidHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual candidate produces the symbolic ternary model, with
sixteen types available and an occupied type set spanning all four
binary dimensions. -/
theorem actual (F : Word→Int) (D : ThirtyTwoReduction.FlatWitness F 16)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a)) :
    Nonempty Witness := by
  classical
  let P := D.H
  let A := D.A
  let : Module Bit P := flat_module A
  let G := P→+Bit
  let : Finite G := Finite.of_injective (fun x : G=>(x : P→Bit)) DFunLike.coe_injective
  let : Fintype G := Fintype.ofFinite _
  let : Finite (Module.Dual Bit P) := Finite.of_injective
    (fun x : Module.Dual Bit P=>(x : P→Bit)) DFunLike.coe_injective
  let : Fintype (Module.Dual Bit P) := Fintype.ofFinite _
  let v := typ A
  let R := Slot (residue F A)
  let t (i : Index) : T := sign F A i
  let Y (r : R) (i : Index) : T := row F A r i
  have hCP : Fintype.card P=16 := by rw [←Nat.card_eq_fintype_card]; exact D.card
  have hG : Fintype.card G=16 := by
    rw [Fintype.card_congr (dualEquiv P),Module.card_eq_pow_finrank (K:=Bit) (V:=Module.Dual Bit P),
      Subspace.dual_finrank_eq,←Module.card_eq_pow_finrank (K:=Bit) (V:=P),hCP]
  have hGDim : Module.finrank Bit G=4 := by
    have H := Module.card_eq_pow_finrank (K:=Bit) (V:=G)
    rw [hG,ZMod.card] at H
    exact (Nat.pow_right_injective (by decide : 1<(2:Nat))) H.symm
  let S := Submodule.span Bit (Set.range v)
  let E (p : P) : Module.Dual Bit S :=
    VolumeRankOne.linear (T := S) (U := Bit) { toFun := fun s=>s.val p, map_zero' := rfl,map_add' := fun _ _=>rfl }
  have hE : Function.Injective E := by
    intro p q h
    apply generator_probe_injective A
    funext i
    let s : S := ⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩
    exact congrArg (fun f : Module.Dual Bit S=>f s) h
  let : Finite (Module.Dual Bit S) := Finite.of_injective
    (fun x : Module.Dual Bit S=>(x:S→Bit)) DFunLike.coe_injective
  let : Fintype (Module.Dual Bit S) := Fintype.ofFinite _
  have hLow := Fintype.card_le_of_injective E hE
  rw [hCP,Module.card_eq_pow_finrank (K:=Bit) (V:=Module.Dual Bit S),ZMod.card,
    Subspace.dual_finrank_eq (K := Bit) (V := S)] at hLow
  have hSpan : S=⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [hGDim]
    have H := Submodule.finrank_le S
    rw [hGDim] at H
    by_cases h : 4≤Module.finrank Bit S
    · omega
    have hpow : (2:Nat)^(Module.finrank Bit S)≤2^3 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨hR0,hRp,hRPos,hRDiv⟩ := residue_props F A h0 hpar D.dominates
  obtain ⟨hFirst,hThird⟩ := moments F A h0 hpar hcap D.dominates
  refine ⟨{
    G := G
    R := R
    model := {
      v := v
      t := t
      Y := Y
      countG := hG
      countR := sixteen_slots _ hR0 hRPos hRDiv
      spans := hSpan
      sum_v := generator_probe_sum A
      recover := ?_
      tsq := ?_
      ysq := ?_
      first := ?_
      third := ?_
      independent_pair := no_parallel F A h0 hpar hcap D.dominates } }⟩
  · intro i hi
    have H := capped_candidate_four_to_six A F h0 hpar hcap D.dominates i hi
    unfold rep
    exact ⟨by convert H.1 using 3 <;> rfl, by convert H.2 using 3 <;> rfl⟩
  · intro i
    have h := literal_sign F hpar hcap A.center i
    change sign F A i=1 ∨ sign F A i= -1 at h
    unfold t
    rcases h with h|h <;> rw [h] <;> decide
  · intro r i
    have h := literal_sign F hpar hcap r.1 i
    change row F A r i=1 ∨ row F A r i= -1 at h
    unfold Y
    rcases h with h|h <;> rw [h] <;> decide
  · intro i
    have h := hFirst i
    change _=4-(if v i=0 then 8*sign F A i else 0) at h
    by_cases he : v i=0
    · rw [ite_eq_left he] at h ⊢
      have h' := congrArg (fun x : Int=>(x:T)) h
      push_cast at h'
      change (∑ a : R,Y a i)=(4:T)-8*t i at h'
      have H : ∀ a : T, 4-8*a=1+a := by decide
      exact h'.trans (H _)
    · rw [ite_eq_right he] at h ⊢
      have h' := congrArg (fun x : Int=>(x:T)) h
      push_cast at h'
      change (∑ a : R,Y a i)=(4:T)-0 at h'
      exact h'.trans (by decide)
  · intro i j k hij hik hjk
    have h := hThird i j k hij hik hjk
    change _=(if v k=v i+v j then -8*sign F A i*sign F A j*sign F A k else 0) at h
    by_cases he : v k=v i+v j
    · rw [ite_eq_left he] at h ⊢
      have h' := congrArg (fun x : Int=>(x:T)) h
      push_cast at h'
      change _=(-8:T)*t i*t j*t k at h'
      rw [show (-8:T)=1 by decide,one_mul] at h'
      exact h'
    · rw [ite_eq_right he] at h ⊢
      have h' := congrArg (fun x : Int=>(x:T)) h
      push_cast at h'
      exact h'

#print axioms equations
#print axioms no_parallel
#print axioms actual
end
end Zaremsky.TernaryModel
