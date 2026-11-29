import ZaremskyFlatRankBound
import ZaremskyThirtyTwoReduction

namespace Zaremsky.ExcludeFive
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.FlatOutsideRecovery Zaremsky.RecoveryCandidate
open Zaremsky.Fourier Zaremsky.SparseBaseline

/-- The restriction to a space of eight types and one translate is
enough to separate at most sixteen directions. -/
theorem separated_card {P : Type*} [AddCommGroup P] [Fintype P]
    (v : Index → (P →+ Bit)) (hSep : Function.Injective (fun p i => v i p))
    (U : AddSubgroup (P →+ Bit)) (b : P→+Bit) (hU : Nat.card U≤8)
    (hCover : ∀ i,v i∈U ∨ v i+b∈U) : Fintype.card P≤16 := by
  classical
  let U' := CubicCoordinates.linearize U
  let T := Module.Dual Bit U'
  letI : Finite U := Finite.of_injective
    (fun x : U => ((x.val : P→+Bit) : P→Bit)) (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  letI : Fintype U' := Fintype.ofFinite U
  letI : Finite T := Finite.of_injective
    (fun f : T => (f : U'→Bit)) (fun _ _ h => DFunLike.coe_injective h)
  letI : Fintype T := Fintype.ofFinite T
  have hT : Fintype.card T = Fintype.card U' := by
    rw [Module.card_eq_pow_finrank (K:=Bit) (V:=T)]
    change (Fintype.card Bit)^Module.finrank Bit (Module.Dual Bit U')=Fintype.card U'
    rw [Subspace.dual_finrank_eq (K := Bit) (V := U'),←Module.card_eq_pow_finrank (V:=U')]
  let ev (p : P) : U'→+Bit := {
    toFun := fun h => h.val p
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  let f (p : P) : T × Bit := (VolumeRankOne.linear (T := U') (U := Bit) (ev p), b p)
  have hf : Function.Injective f := by
    intro p q h
    have hb : b p=b q := congrArg Prod.snd h
    have hu (z : P→+Bit) (hz : z∈U) : z p=z q := by
      have he := congrArg (fun x : T×Bit => x.1 ⟨z,hz⟩) h
      exact he
    apply hSep
    funext i
    rcases hCover i with hi|hi
    · exact hu _ hi
    · have H := hu _ hi
      change v i p+b p=v i q+b q at H
      rw [hb] at H
      exact add_right_cancel H
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,ZMod.card,hT,←Nat.card_eq_fintype_card (α:=U')] at hc
  change Fintype.card P≤Nat.card U*2 at hc
  omega

/-- There are no dominated affine flats of mass two above rank four.
The proof needs no enumeration of individual kernel codes. -/
theorem dominated_flat_order_le16 {P : Type*} [AddCommGroup P] [Fintype P]
    (A : IndexedFlat P) (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hdom : ∀ a∈labels,walsh (physical A) a≤walsh F a) : Fintype.card P≤16 := by
  classical
  by_cases hc : Fintype.card P≤16
  · exact hc
  let G := P→+Bit
  letI : Finite G := Finite.of_injective (fun q : G => (q : P→Bit))
    (fun _ _ h => DFunLike.coe_injective h)
  let v (i : Index) : G := probe A (generator i)
  obtain ⟨a,ha⟩ := dominated_flat_has_six A F h0 hpar hcap hdom (by omega)
  let p : G→+Bit := { toFun := fun g=>g a, map_zero' := rfl,map_add' := fun _ _ => rfl }
  have hout : (outSlots v p).card=6 := ha
  have hR (i : Index) (hi : v i≠0) : 4≤(rep v i).card := by
    have H := (capped_candidate_four_to_six A F h0 hpar hcap hdom i hi).1
    unfold rep
    convert H using 3
  obtain ⟨U,b,hU,hCov⟩ := FlatRankBound.parallel_cover v p (by simp [Index,Coord]) hout hR
  exact separated_card v (generator_probe_injective A) U b hU hCov

/-- The least normalized denominator 32 is impossible. -/
theorem raw_divisible_1024 (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : ∀ a∈labels,walsh F a%1024=0 := by
  rcases ThirtyTwoReduction.candidate F h0 hpar hcap hpos with h|D
  · exact h
  exfalso
  obtain ⟨D⟩ := D
  have h := dominated_flat_order_le16 D.A F h0 hpar hcap D.dominates
  have hd := D.card
  rw [←Nat.card_eq_fintype_card,hd] at h
  omega

/-- Only least normalized denominators 8 and 16 remain. -/
def Remaining : Prop :=
  ∀ F : Word→Int,
    F FlatRemoval.origin=6 →
    (∀ x∈labels,F x%2=w x%2) →
    (∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x)) →
    (∀ x∈labels,0≤walsh F x) →
    (∀ x∈labels,walsh F x%1024=0) →
    ∀ x∈labels,walsh F x%4096=0

open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport Zaremsky.BoxSmith

theorem original_manhattan_rips_noncontractible_of_remaining
    (hmid : Remaining) : ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) :=
  ExcludeSevenSix.original_manhattan_rips_noncontractible_of_remaining
    (fun F h0 hp hc hpos _ => hmid F h0 hp hc hpos (raw_divisible_1024 F h0 hp hc hpos))

#print axioms dominated_flat_order_le16
#print axioms raw_divisible_1024
#print axioms original_manhattan_rips_noncontractible_of_remaining
end Zaremsky.ExcludeFive
