import ZaremskyCarrierSixteen

namespace Zaremsky.ExcludeFour
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.QuadraticWalsh Zaremsky.MaskChart Zaremsky.MaskFlatExclusion
open Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.TwoFlatObstruction Zaremsky.VolumeForms Zaremsky.GeneralSliceSurplus
open Zaremsky.CubicSlices Zaremsky.CubicNormalForm Zaremsky.CubicContractions

open Zaremsky.ThirtyTwoReduction

variable {F : Word→Int}
noncomputable section
local instance {H U : Type} [AddCommGroup H] [AddCommGroup U] [Fintype H]
    (A : H→+U) : Fintype A.ker := Fintype.ofFinite _

theorem from_quadratic (C : Chart F (8*128) 32 2) (hq : QuadraticPolar.hasPolar C.q)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a) : Nonempty (FlatWitness F 32) := by
  classical
  have hb := CarrierSixteen.only_maximum C hq h0 hpar hpos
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
  have hc : Nat.card B.ker=32 := by
    have h := B.ker.card_mul_index
    rw [hidx,Nat.card_eq_fintype_card (α:=C.H),C.card] at h
    change Nat.card B.ker*4=128 at h
    omega
  have hdom (w : Word) (hw : w∈labels) : walsh (physical A) w≤walsh F w := by
    let l : Label := ⟨w,hw⟩
    change walsh (physical A) l.val≤walsh F l.val
    rw [raw_indicator A 1024 (by rw [←Nat.card_eq_fintype_card,hc]; decide)]
    by_cases hl : l∈points A
    · rw [ite_eq_left hl]
      obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj l
      rw [←hv] at hl ⊢
      obtain ⟨y,hy,hby⟩ := (mem_flat C B a v).mp hl
      have h : y-a∈B.ker := by change B (y-a)=0; rw [map_sub,hby,sub_self]
      rw [←hy]
      apply MaskChart.cost F 1024 (by decide) hpos
      change mask F (8*128) (C.b+C.incl y)=1
      rw [C.eval]
      exact (ha y).mpr h
    · rw [ite_eq_right hl]
      exact hpos w hw
  exact ⟨{H:=B.ker,A:=A,card:=hc,dominates:=hdom}⟩

/-- The least normalized denominator sixteen is impossible. -/
theorem raw_divisible_2048 (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : ∀ a∈labels,walsh F a%2048=0 := by
  rcases StrongSquare.candidate_sixteen F h0 hpar hcap hpos
      (ExcludeFive.raw_divisible_1024 F h0 hpar hcap hpos) with h|⟨hd,hlo,hhi⟩
  · exact h
  exfalso
  let C : Chart F (8*128) 32 9 := {
    H := V
    incl := AddMonoidHom.id V
    injective := Function.injective_id
    b := 0
    q := mask F 1024
    card := by rw [←Nat.card_eq_fintype_card,AffineFibers.ambient_card]; decide
    degree := hd
    hweight := by rw [ExcludeSevenSix.weight_mask]; exact ⟨hlo,hhi⟩
    eval := fun x => by simp
    off := fun x h => (h ⟨x,by simp⟩).elim }
  have h : Nonempty (FlatWitness F 32) := by
    rcases quadratic_or_flat (k:=8*128) (m:=32) (by decide) (by decide) h0 hpar hpos
      9 (by decide) C with h|⟨D,hq⟩
    · exact h
    · exact from_quadratic D hq h0 hpar hpos
  obtain ⟨A⟩ := h
  have hc := ExcludeFive.dominated_flat_order_le16 A.A F h0 hpar hcap A.dominates
  rw [←Nat.card_eq_fintype_card,A.card] at hc
  omega

/-- Only least normalized denominator eight remains. -/
def Remaining : Prop :=
  ∀ F : Word→Int,
    F FlatRemoval.origin=6 →
    (∀ x∈labels,F x%2=w x%2) →
    (∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x)) →
    (∀ x∈labels,0≤walsh F x) →
    (∀ x∈labels,walsh F x%2048=0) →
    ∀ x∈labels,walsh F x%4096=0

open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport Zaremsky.BoxSmith

theorem original_manhattan_rips_noncontractible_of_remaining
    (hmid : Remaining) : ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) :=
  ExcludeFive.original_manhattan_rips_noncontractible_of_remaining
    (fun F h0 hp hc hpos _ => hmid F h0 hp hc hpos (raw_divisible_2048 F h0 hp hc hpos))

#print axioms raw_divisible_2048
#print axioms original_manhattan_rips_noncontractible_of_remaining
end
end Zaremsky.ExcludeFour
