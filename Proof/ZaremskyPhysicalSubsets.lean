import ZaremskyPolarPhysical
import ZaremskyQuarterTrade

namespace Zaremsky.PhysicalSubsets
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.PolarCoordinates Zaremsky.PolarPhysical
open Zaremsky.RecoveryCandidate Zaremsky.AffineBaseline Zaremsky.QuarterTrade
open Zaremsky.TailContainer

def argument (S : Finset Index) : V := ∑ i ∈ S, gen i

theorem physical_arg (S : Finset Index) (i : Index) :
    physicalBit (argument S) i = (S.card : Bit) + (if i∈S then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    cases i <;> simp [argument,physicalBit]
  | insert j S hj ih =>
    rw [argument,Finset.sum_insert hj,physical_add,physical_gen,Finset.card_insert_of_notMem hj]
    change (if i=j then 0 else 1)+(physicalBit (argument S) i)=_
    rw [ih,Nat.cast_add,Nat.cast_one]
    by_cases he : i=j
    · subst j
      simp only [ite_true,ite_eq_right hj,Finset.mem_insert,true_or,zero_add,add_zero]
      rw [add_assoc,CubicNormalForm.binary_add_self,add_zero]
    · simp only [Finset.mem_insert,he,false_or,ite_false]
      ring

theorem weight_arg (S : Finset Index) :
    weight (argument S) = if S.card%2=0 then S.card else 15-S.card := by
  classical
  rw [weight_card]
  have hin (i : Index) : i ∈ (Finset.univ.filter fun i : Index => physicalBit (argument S) i=1) ↔
      (if S.card%2=0 then i∈S else i∉S) := by
    rw [Finset.mem_filter,physical_arg]
    by_cases h : S.card%2=0
    · have hc : (S.card:Bit)=0 := (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr h
      simp only [hc,zero_add,ite_eq_left h,Finset.mem_univ,true_and]
      by_cases hi : i∈S <;> simp [hi]
    · have h' : S.card%2=1 := by omega
      have hc : (S.card:Bit)=1 := (ZMod.natCast_eq_natCast_iff' _ 1 2).mpr h'
      simp only [hc,ite_eq_right h,Finset.mem_univ,true_and]
      by_cases hi : i∈S
      · rw [ite_eq_left hi]
        have hh : (1:Bit)+1≠1 := by decide
        simp [hi,hh]
      · simp [hi]
  by_cases h : S.card%2=0
  · have H : (Finset.univ.filter fun i : Index => physicalBit (argument S) i=1) = S := by
      ext i
      rw [hin,ite_eq_left h]
    rw [H,ite_eq_left h]
  · have H : (Finset.univ.filter fun i : Index => physicalBit (argument S) i=1) = Finset.univ \ S := by
      ext i
      rw [hin,ite_eq_right h]
      simp
    rw [H,ite_eq_right h,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ]
    have hI : Fintype.card Index=15 := by decide
    rw [hI]

theorem pair_arg (a : V) (S : Finset Index) :
    pairing a (argument S) = ∏ i ∈ S, (phase (physicalBit a i):ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [argument,Finset.sum_empty,Finset.prod_empty]
    unfold pairing
    rw [encode_zero,FlatRemoval.chi_origin]
    norm_num
  | insert i S hi ih =>
    rw [argument,Finset.sum_insert hi,←pairing_mul,Finset.prod_insert hi,pairing_gen]
    exact congrArg ((phase (physicalBit a i):ℚ)*·) ih

theorem arg_surj (v : V) :
    ∃ S : Finset Index, S.card%2=0 ∧ argument S=v := by
  classical
  let S := Finset.univ.filter (fun i => physicalBit v i=1)
  have hcard : S.card=weight v := (weight_card v).symm
  have he : S.card%2=0 := by rw [hcard,weight_eq,fullWeight]; omega
  refine ⟨S,he,?_⟩
  funext i
  have h := physical_arg S (some i)
  have hc : (S.card:Bit)=0 := (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr he
  rw [hc,zero_add] at h
  change argument S i = v i
  rw [show argument S i=physicalBit (argument S) (some i) from rfl,h]
  by_cases hi : v i=1
  · rw [ite_eq_left (show some i ∈ S from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)]; exact hi.symm
  · have hv : v i=0 := by
      have hh : ∀ z : Bit, z=0 ∨ z=1 := by decide
      exact (hh (v i)).resolve_right hi
    rw [ite_eq_right (show some i ∉ S from fun hm => hi (Finset.mem_filter.mp hm).2)]; exact hv.symm

theorem w_arg (S : Finset Index) :
    w (encode (argument S)).val = 6-(if S.card%2=0 then S.card else 15-S.card : Nat)/2 := by
  unfold w
  rw [←weight_eq,weight_arg]

#print axioms arg_surj
end Zaremsky.PhysicalSubsets
