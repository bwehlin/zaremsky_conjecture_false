import ZaremskyEvenShell

namespace Zaremsky.EighthEqualPairs
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.DiagonalFour Zaremsky.CubicOrthogonal Zaremsky.TailContainer
open Zaremsky.QuadraticMaskSpectrum Zaremsky.Fourier Zaremsky.WalshDual
open Zaremsky.MaskProjection Zaremsky.AffineEvaluationRank Zaremsky.QuadraticWeight Zaremsky.MaskChart
open Zaremsky.EighthPhysical Zaremsky.EighthAnnihilator
open Zaremsky.RecoveryCandidate Zaremsky.ActiveSupport Zaremsky.EvenShell

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section

def annihilator (F : Word→Int) (a : V) : Submodule Bit V :=
  (directions (mask F 2048) a).dualAnnihilator.comap pairingEquiv.toLinearMap

theorem ann_dim (F : Word→Int) (a : V) (ha : mask F 2048 a=1) :
    Module.finrank Bit (annihilator F a)+affineRank (mask F 2048)=15 := by
  let W := directions (mask F 2048) a
  let U := annihilator F a
  let dual : U→ₗ[Bit] W.dualAnnihilator := {
    toFun := fun x=>⟨linear x.val,x.property⟩
    map_add' := fun _ _=>Subtype.ext (by simp)
    map_smul' := fun _ _=>Subtype.ext (by simp) }
  have hD : Function.Bijective dual := by
    refine ⟨fun x y h=>Subtype.ext (nondegenerate (congrArg Subtype.val h)),fun y=>?_⟩
    obtain ⟨x,hx⟩ := pairingEquiv.surjective y.val
    have hxU : x∈U := by change pairingEquiv x∈W.dualAnnihilator; rw [hx]; exact y.property
    exact ⟨⟨x,hxU⟩,Subtype.ext hx⟩
  have hDim : Module.finrank Bit U=Module.finrank Bit W.dualAnnihilator :=
    (LinearEquiv.ofBijective dual hD).finrank_eq
  have hRank := evaluation_rank (mask F 2048) a ha
  change affineRank (mask F 2048)=Module.finrank Bit W+1 at hRank
  have hAnn := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [show Module.finrank Bit V=14 from Module.finrank_fin_fun _,←hDim] at hAnn
  change Module.finrank Bit U+affineRank (mask F 2048)=15
  omega

theorem ann_agree (F : Word→Int) (a : V) (x : annihilator F a) (b : Label)
    (hb : (walsh F b.val/2048)%2=1) :
    χ (encode x.val).val b.val=χ (encode x.val).val (encode a).val := by
  obtain ⟨v,hv⟩ := encode_surj b
  have hv' : mask F 2048 v=1 := by
    unfold mask
    rw [hv]
    exact (ZMod.intCast_eq_intCast_iff' _ 1 2).mpr hb
  let W := directions (mask F 2048) a
  have hW : v-a∈W := Submodule.subset_span ⟨v,hv',rfl⟩
  have hU : linear x.val∈W.dualAnnihilator := x.property
  have hz := (Submodule.mem_dualAnnihilator _).mp hU _ hW
  have hE : linear x.val v=linear x.val a := sub_eq_zero.mp
    (((linear x.val).toAddMonoidHom.map_sub v a).symm.trans hz)
  rw [←hv,←character,←character,hE]

def physicalMap : V→ₗ[Bit] (Index→Bit) :=
  VolumeRankOne.linear {
    toFun := PolarPhysical.physicalBit
    map_zero' := by funext i; cases i <;> simp [PolarPhysical.physicalBit]
    map_add' := fun _ _=>funext (PolarPhysical.physical_add _ _) }

theorem physicalMap_inj : Function.Injective physicalMap := by
  intro x y h
  funext i
  exact congrFun h (some i)

theorem physicalMap_even (x : V) : (∑ i,physicalMap x i)=0 := by
  change (∑ i : Index,PolarPhysical.physicalBit x i)=0
  rw [Fintype.sum_option]
  change (∑ i : Fin 14,x i)+(∑ i : Fin 14,x i)=0
  exact CubicNormalForm.binary_add_self _

theorem physicalMap_weight (x : V) : weight (physicalMap x)=PolarPhysical.weight x := by
  rw [PolarPhysical.weight_card]
  rfl

/-- At dimension equality every pair of active physical coordinates
is an annihilator test of absolute value five. -/
theorem equal_pairs (F : Word→Int) (a : V) (ha : mask F 2048 a=1)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels,0≤walsh F a)
    (hdiv : ∀ a∈labels,walsh F a%2048=0)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hm : 2≤residual F) (hm' : residual F≤8)
    (hK : affineRank (mask F 2048)+residual F=16) :
    ∃ S : Finset Index,S.card=residual F ∧
      ∀ i∈S,∀ j∈S,i≠j →
        let x := PhysicalSubsets.argument ({i,j}:Finset Index)
        (F (encode x).val=5 ∨ F (encode x).val= -5) ∧
        ∀ b : Label,(walsh F b.val/2048)%2=1 →
          χ (encode x).val b.val=χ (encode x).val (encode a).val := by
  classical
  let U := annihilator F a
  letI : Fintype U := Fintype.ofFinite U
  let f := physicalMap.comp U.subtype
  let g := (read F a).comp U.subtype
  let S := active f.toAddMonoidHom
  have hf : Function.Injective f := physicalMap_inj.comp Subtype.val_injective
  have he (x : U) : (∑ i,f x i)=0 := physicalMap_even x.val
  have hWt (x : U) : weight (f x)≤weight (g x) := by
    change weight (physicalMap x.val)≤weight (read F a x.val)
    rw [physicalMap_weight,read_weight]
    exact (physical_weight F (encode a) x.val h0 hpos hdiv hcap hm' (ann_agree F a x)).1
  have hFin : Module.finrank Bit U+1=Fintype.card (Slots F) := by
    rw [slots_card]
    have H := ann_dim F a ha
    change Module.finrank Bit U+affineRank (mask F 2048)=15 at H
    omega
  have hSlots : 2≤Fintype.card (Slots F) := hm.trans (slots_card F).ge
  obtain ⟨hS,hSame,hSurj⟩ := EvenShell.equality f g hf he hWt hSlots hFin
  refine ⟨S,hS.trans (slots_card F),?_⟩
  intro i hi j hj hij
  let i' : {k // k∈S} := ⟨i,hi⟩
  let j' : {k // k∈S} := ⟨j,hj⟩
  have hij' : i'≠j' := fun h=>hij (congrArg Subtype.val h)
  let u₁ : {k // k∈S}→Bit := Pi.single i' 1
  let u₂ : {k // k∈S}→Bit := Pi.single j' 1
  let y := u₁+u₂
  have hy : y∈LinearMap.ker (sumBit {k // k∈S}) := by
    apply LinearMap.mem_ker.mpr
    change sumBit _ (u₁+u₂)=0
    rw [map_add]
    have h₁ : sumBit {k // k∈S} u₁=1 := by change (∑ k,u₁ k)=1; simp [u₁,Pi.single_apply]
    have h₂ : sumBit {k // k∈S} u₂=1 := by change (∑ k,u₂ k)=1; simp [u₂,Pi.single_apply]
    rw [h₁,h₂]
    decide
  obtain ⟨u,hu⟩ := hSurj ⟨y,hy⟩
  let x := PhysicalSubsets.argument ({i,j}:Finset Index)
  have hxval : u.val=x := by
    apply physicalMap_inj
    funext k
    have hA := PhysicalSubsets.physical_arg ({i,j}:Finset Index) k
    rw [Finset.card_pair hij] at hA
    have Z : ((2:Nat):Bit)=0 := by decide
    rw [Z,zero_add] at hA
    change physicalMap x k=if k∈({i,j}:Finset Index) then 1 else 0 at hA
    rw [hA]
    by_cases hk : k∈S
    · have H : physicalMap u.val k=y ⟨k,hk⟩ :=
        congrFun (congrArg Subtype.val hu) ⟨k,hk⟩
      rw [H]
      by_cases h₁ : k=i
      · subst k
        simp [y,u₁,u₂,Pi.single_apply,i',j',hij,Ne.symm hij,Subtype.ext_iff]
      by_cases h₂ : k=j
      · subst k
        simp [y,u₁,u₂,Pi.single_apply,i',j',hij,Ne.symm hij,Subtype.ext_iff]
      rw [if_neg (by simp [h₁,h₂])]
      have h₁' : (⟨k,hk⟩:{k // k∈S})≠i' := fun h=>h₁ (congrArg Subtype.val h)
      have h₂' : (⟨k,hk⟩:{k // k∈S})≠j' := fun h=>h₂ (congrArg Subtype.val h)
      simp [y,u₁,u₂,Pi.single_apply,h₁',h₂']
    · have h₁ : k≠i := fun h=>hk (h.symm ▸ hi)
      have h₂ : k≠j := fun h=>hk (h.symm ▸ hj)
      rw [if_neg (by simp [h₁,h₂])]
      exact (by decide : ∀ b : Bit,b≠1 → b=0) _
        (fun h=>hk ((mem_active _ _).mpr ⟨u,h⟩))
  change (F (encode x).val=5 ∨ F (encode x).val= -5) ∧ _
  have hW : PolarPhysical.weight x=2 := by
    unfold x
    rw [PhysicalSubsets.weight_arg,Finset.card_pair hij]
    decide
  have hD := hSame u
  change weight (physicalMap u.val)=weight (read F a u.val) at hD
  rw [hxval,physicalMap_weight,hW,read_weight] at hD
  have hg := ann_agree F a u
  have hvalue := twisted_value F (encode a) (encode u.val) h0 hpos hdiv hg
  rw [hxval,←hD] at hvalue
  exact ⟨by rcases chi_cases (encode x).val (encode a).val with h|h <;> rw [h] at hvalue <;> omega,
    fun b hb=>by simpa only [hxval] using hg b hb⟩

#print axioms equal_pairs
end
end Zaremsky.EighthEqualPairs
