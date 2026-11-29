import ZaremskyEighthPhysical

namespace Zaremsky.WalshDual
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.ResidualSamples Zaremsky.QuadraticMaskSpectrum

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section

def whole : IndexedFlat V := {
  center := encode 0
  shift := encode
  shift_zero := encode_zero
  shift_add := encode_add
  shift_injective := fun _ _ h=>encode_inj h }

def additive : V→+ (V→+Bit) := {
  toFun := fun v=>probe whole (encode v).val
  map_zero' := by
    ext a
    change toBit (dot (encode 0).val (encode a).val)=0
    rw [encode_zero]
    have hh : χ FlatRemoval.origin (encode a).val=1 := by rw [chi_symm,FlatRemoval.chi_origin]
    unfold χ at hh
    cases he : dot FlatRemoval.origin (encode a).val <;> simp [he,sgn,toBit] at hh ⊢
  map_add' := by
    intro x y
    rw [encode_add]
    exact probe_xor whole _ _ ((mem_words_length (encode x).property).trans (mem_words_length (encode y).property).symm) }

def linear : V→ₗ[Bit] Module.Dual Bit V :=
  VolumeRankOne.linear (AddMonoidHom.comp
    { toFun := VolumeRankOne.linear
      map_zero' := by ext x; rfl
      map_add' := fun _ _=>by ext x; rfl } additive)

theorem character (x y : V) : phase (linear x y)=χ (encode x).val (encode y).val := by
  change phase (toBit (dot (encode x).val (encode y).val)) = sgn (dot (encode x).val (encode y).val)
  cases dot (encode x).val (encode y).val <;> decide

theorem nondegenerate : Function.Injective linear := by
  intro x y he
  have hz : linear (x-y)=0 := (linear.toAddMonoidHom.map_sub x y).trans (sub_eq_zero.mpr he)
  suffices hzero : x-y=0 from sub_eq_zero.mp hzero
  by_cases h : x-y=0
  · exact h
  let v := x-y
  have hv : (encode v).val≠FlatRemoval.origin := fun h' =>
    h (encode_inj (Subtype.ext (h'.trans encode_zero.symm)))
  have hn := ExtendedBoundaryCorrection.bits_pos (encode v) hv
  have hSum := nontrivial_character_sum _ (encode v).property hn
  change (labels.map (χ (encode v).val)).sum=0 at hSum
  rw [←sum_labels (χ (encode v).val)] at hSum
  have hOn (a : Label) : χ (encode v).val a.val=1 := by
    obtain ⟨b,hb⟩ := encode_surj a
    rw [←hb,←character]
    have hh : linear v b=0 := congrArg (fun f : Module.Dual Bit V=>f b) hz
    rw [hh]
    decide
  simp only [hOn,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,TailProjection.nat_card_label] at hSum
  contradiction

def pairingEquiv : V ≃ₗ[Bit] Module.Dual Bit V :=
  LinearEquiv.ofBijective linear (by
    refine ⟨nondegenerate,?_⟩
    letI : Finite (Module.Dual Bit V) := Finite.of_injective
      (fun f : Module.Dual Bit V=>(f : V→Bit)) DFunLike.coe_injective
    letI : Fintype (Module.Dual Bit V) := Fintype.ofFinite _
    apply (Fintype.bijective_iff_injective_and_card _).mpr ?_ |>.2
    refine ⟨nondegenerate,?_⟩
    rw [Module.card_eq_pow_finrank (K:=Bit) (V:=V),
      Module.card_eq_pow_finrank (K:=Bit) (V:=Module.Dual Bit V),Subspace.dual_finrank_eq])

#print axioms nondegenerate
#print axioms pairingEquiv
end
end Zaremsky.WalshDual
