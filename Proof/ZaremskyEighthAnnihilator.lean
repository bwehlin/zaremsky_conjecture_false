import ZaremskyWalshDual

namespace Zaremsky.EighthAnnihilator
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.TailContainer Zaremsky.EighthPhysical Zaremsky.EighthMask
open Zaremsky.WalshDual Zaremsky.MaskChart Zaremsky.AffineEvaluationRank Zaremsky.MaskProjection
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.QuadraticMaskSpectrum

set_option maxRecDepth 4096
noncomputable section

abbrev Slots (F : Word→Int) := Σ a : Label,Fin (counts F a/2)

theorem slots_card (F : Word→Int) : Fintype.card (Slots F)=residual F := by
  rw [Fintype.card_sigma]
  simp [EighthPhysical.residual]

def read (F : Word→Int) (a : V) : V→ₗ[Bit] (Slots F→Bit) where
  toFun x i := linear x (wordEquiv.symm i.1+a)
  map_add' x y := by funext i; simp
  map_smul' b x := by funext i; simp

-- `;` would fail: some `<;>` branches close early, which the linter misses.
set_option linter.unusedTactic false in
theorem read_weight (F : Word→Int) (a x : V) :
    QuadraticWeight.weight (read F a x)=disagreement F (encode a) (encode x) := by
  classical
  unfold QuadraticWeight.weight disagreement
  rw [Finset.card_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro b _
  have H (j : Fin (counts F b/2)) : read F a x ⟨b,j⟩=1 ↔
      χ (encode x).val b.val≠χ (encode x).val (encode a).val := by
    have he := wordEquiv.apply_symm_apply b
    change encode (wordEquiv.symm b)=b at he
    have h : phase (linear x (wordEquiv.symm b+a))=χ (encode x).val b.val*χ (encode x).val (encode a).val := by
      have hadd : ∀ a b : Bit,phase (a+b)=phase a*phase b := by decide
      rw [map_add,hadd,character,character,he]
    have h' : read F a x ⟨b,j⟩=linear x (wordEquiv.symm b+a) := rfl
    have hb : ∀ s : Bit,s=0 ∨ s=1 := by decide
    rw [h']
    rcases hb (linear x (wordEquiv.symm b+a)) with h₁|h₁ <;> rw [h₁] at h ⊢ <;>
      rcases chi_cases (encode x).val b.val with h₂|h₂ <;>
      rcases chi_cases (encode x).val (encode a).val with h₃|h₃ <;>
      rw [h₂,h₃] at h ⊢ <;> (norm_num [phase] at h <;> norm_num [phase])
  simp only [H,ne_eq,ite_not,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
  split <;> simp

def binary_charge (I : Type*) [Fintype I] : (I→Bit)→ₗ[Bit] Bit where
  toFun x := ∑ i,x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' b x := by simp [Finset.mul_sum,smul_eq_mul]

private theorem even_charge_generic {I : Type*} [Fintype I] (f : I→Bit)
    (h : 2∣QuadraticWeight.weight f) : binary_charge I f=0 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mpr at h
  have H : binary_charge I f = (QuadraticWeight.weight f : Bit) := by
    change (∑ i,f i)=_
    unfold QuadraticWeight.weight
    rw [Finset.card_filter,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    split <;> rename_i hh
    · simpa using hh
    · have he : ∀ x : Bit,x≠1 → x=0 := by decide
      exact he _ hh
  exact H.trans h

private theorem binary_even_rank (I : Type*) [Fintype I] [Nonempty I] :
    Module.finrank Bit ↥(LinearMap.ker (binary_charge I))+1=Fintype.card I := by
  classical
  let i : I := Classical.arbitrary I
  have hs : Function.Surjective (binary_charge I) := by
    intro b
    refine ⟨Pi.single i b,?_⟩
    change (∑ j, Pi.single i b j)=b
    simp [Pi.single_apply]
  have h := LinearMap.finrank_range_add_finrank_ker (binary_charge I)
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  omega

abbrev charge (F : Word→Int) := binary_charge (Slots F)

theorem even_charge (F : Word→Int) (f : Slots F→Bit)
    (h : 2∣QuadraticWeight.weight f) : charge F f=0 :=
  even_charge_generic f h

theorem rank_even (F : Word→Int) (hm : 0<residual F) :
    Module.finrank Bit ↥(LinearMap.ker (charge F))+1=residual F := by
  have : Nonempty (Slots F) := Fintype.card_pos_iff.mp (by rw [slots_card]; exact hm)
  exact (binary_even_rank (Slots F)).trans (slots_card F)

theorem zero_physical (x : V) (h : PolarPhysical.weight x=0) : x=0 := by
  classical
  funext i
  have hx := Finset.single_le_sum (f:=fun j : RecoveryCandidate.Index=>(PolarPhysical.physicalBit x j).val)
    (fun j _=>Nat.zero_le _) (Finset.mem_univ (some i))
  change (x i).val≤PolarPhysical.weight x at hx
  have H : (x i).val=0 := by omega
  have hB : ∀ b : Bit,b.val=0 → b=0 := by decide
  exact hB _ H

/-- The original caps force the affine span of a large eighth mask
to have dimension at least fifteen minus the number of residual slots. -/
theorem rank_lower (F : Word→Int) (a : V) (ha : mask F 2048 a=1)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels,0≤walsh F a)
    (hdiv : ∀ a∈labels,walsh F a%2048=0)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hm : 0<residual F) (hm' : residual F≤8) :
    16≤affineRank (mask F 2048)+residual F := by
  classical
  let W := directions (mask F 2048) a
  let U := W.dualAnnihilator.comap pairingEquiv.toLinearMap
  let dual : U→ₗ[Bit] W.dualAnnihilator := {
    toFun := fun x=>⟨linear x.val,x.property⟩
    map_add' := fun _ _=>Subtype.ext (by simp)
    map_smul' := fun _ _=>Subtype.ext (by simp) }
  have hD : Function.Bijective dual := by
    refine ⟨fun x y h=>Subtype.ext (nondegenerate (congrArg Subtype.val h)),fun y=>?_⟩
    obtain ⟨x,hx⟩ := pairingEquiv.surjective y.val
    have hxU : x∈U := by change pairingEquiv x∈W.dualAnnihilator; rw [hx]; exact y.property
    exact ⟨⟨x,hxU⟩,Subtype.ext hx⟩
  have hDim : Module.finrank Bit U = Module.finrank Bit W.dualAnnihilator :=
    (LinearEquiv.ofBijective dual hD).finrank_eq
  have hAgree (x : U) (b : Label) (hb : (walsh F b.val/2048)%2=1) :
      χ (encode x.val).val b.val=χ (encode x.val).val (encode a).val := by
    obtain ⟨v,hv⟩ := encode_surj b
    have hv' : mask F 2048 v=1 := by
      unfold mask
      rw [hv]
      exact (ZMod.intCast_eq_intCast_iff' _ 1 2).mpr hb
    have hW : v-a∈W := Submodule.subset_span ⟨v,hv',rfl⟩
    have hU : linear x.val∈W.dualAnnihilator := x.property
    have hz := (Submodule.mem_dualAnnihilator _).mp hU _ hW
    have hE : linear x.val v=linear x.val a := sub_eq_zero.mp
      (((linear x.val).toAddMonoidHom.map_sub v a).symm.trans hz)
    rw [←hv,←character,←character,hE]
  have hWt (x : U) :
      PolarPhysical.weight x.val≤QuadraticWeight.weight (read F a x.val) ∧ 2∣QuadraticWeight.weight (read F a x.val) := by
    rw [read_weight]
    exact physical_weight F (encode a) x.val h0 hpos hdiv hcap hm' (hAgree x)
  let c : U→ₗ[Bit] ↥(LinearMap.ker (charge F)) := {
    toFun := fun x=>⟨read F a x.val,even_charge F _ (hWt x).2⟩
    map_add' := fun x y=>Subtype.ext ((read F a).map_add x.val y.val)
    map_smul' := fun t x=>Subtype.ext ((read F a).map_smul t x.val) }
  have hI : Function.Injective c := by
    intro x y he
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hZ : read F a (x-y).val=0 := by
      have hX : read F a x.val=read F a y.val := congrArg Subtype.val he
      change read F a (x.val-y.val)=0
      exact ((read F a).toAddMonoidHom.map_sub _ _).trans (sub_eq_zero.mpr hX)
    have hW := (hWt (x-y)).1
    rw [hZ] at hW
    have hzero : QuadraticWeight.weight (0:Slots F→Bit)=0 := by simp [QuadraticWeight.weight]
    rw [hzero] at hW
    exact zero_physical _ (Nat.eq_zero_of_le_zero hW)
  have hP := LinearMap.finrank_le_finrank_of_injective (f:=c) hI
  have hK := evaluation_rank (mask F 2048) a ha
  change affineRank (mask F 2048)=Module.finrank Bit W+1 at hK
  have hAnn := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hV : Module.finrank Bit V=14 := Module.finrank_fin_fun _
  rw [hV,←hDim] at hAnn
  have hE := rank_even F hm
  omega

#print axioms rank_lower
end
end Zaremsky.EighthAnnihilator
