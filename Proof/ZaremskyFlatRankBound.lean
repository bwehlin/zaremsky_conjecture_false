import ZaremskyFlatDirectionOccupancy
import ZaremskyVolumeRankOne
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Zaremsky.FlatRankBound
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.FlatOutsideRecovery Zaremsky.FlatOutsideGraph
open Zaremsky.SixOutsideEdges Zaremsky.CubicNormalForm

variable {I G : Type*} [Fintype I] [DecidableEq G] [AddCommGroup G] [Module Bit G] [Finite G]

omit [Finite G] in
/-- Four disjoint recovery pairs force every inside type into the
small space of outside differences once six inside slots are occupied. -/
theorem all_inside (v : I→G) (p : G→+Bit) (U : AddSubgroup G)
    [DecidablePred (· ∈ U)] (hin : (inSlots v p).card=9)
    (hDiff : ∀ a∈outTypes v p,∀ b∈outTypes v p,a+b∈U)
    (hOcc : 6≤((inSlots v p).filter (fun i=>v i∈U)).card)
    (hR : ∀ i,v i≠0 → 4≤(rep v i).card) :
    ∀ i,p (v i)=0 → v i∈U := by
  classical
  let B := (inSlots v p).filter (fun i=>v i∉U)
  have hB : B.card≤3 := by
    have h := Finset.card_filter_add_card_filter_not
      (s:=inSlots v p) (p:=fun i=>v i∈U)
    change _+B.card=_ at h
    omega
  intro i hi
  by_cases hu : v i∈U
  · exact hu
  exfalso
  have hvi : v i≠0 := fun h=>hu (h.symm ▸ U.zero_mem)
  have hiB : i∈B := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,hu⟩
  let f (a : G) := if a∈U then a+v i else a
  have hbits : ∀ z : Bit,z=0 ∨ z=1 := by decide
  have hmaps : (rep v i).image f ⊆ (B.erase i).image v := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨j,hj,ej⟩,⟨k,hk,ek⟩⟩ := rep_hit v i a ha
    have hpa : p a=0 := by
      rcases hbits (p a) with h|h
      · exact h
      have hjo : v j∈outTypes v p :=
        Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ej,h]⟩,rfl⟩
      have hko : v k∈outTypes v p :=
        Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ek,map_add,h,hi,add_zero]⟩,rfl⟩
      have hd := hDiff _ hjo _ hko
      rw [ej,ek,←add_assoc,binary_add_self,zero_add] at hd
      contradiction
    by_cases h : a∈U
    · have h' : a+v i∉U := by
        intro hm
        have H := U.add_mem h hm
        rw [←add_assoc,binary_add_self,zero_add] at H
        exact hu H
      refine Finset.mem_image.mpr ⟨k,Finset.mem_erase.mpr ⟨hk,?_⟩,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ek,map_add,hpa,hi,add_zero]⟩,by rwa [ek]⟩
      · exact ek.trans (ite_eq_left h).symm
    · refine Finset.mem_image.mpr ⟨j,Finset.mem_erase.mpr ⟨hj,?_⟩,?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [ej,hpa]⟩,by rwa [ej]⟩
      · exact ej.trans (ite_eq_right h).symm
  have hf : ∀ a∈rep v i,f a=a ∨ f a=a+v i := by
    intro a _
    dsimp [f]
    split <;> simp
  have hc := (Finset.card_le_card hmaps).trans Finset.card_image_le
  rw [Finset.card_image_of_injOn (choice_inj v i f hf),Finset.card_erase_of_mem hiB] at hc
  have H := hR i hvi
  omega

omit [DecidableEq G] [Module Bit G] [Finite G] in
theorem inside_count (v : I→G) (p : G→+Bit)
    (hI : Fintype.card I=15) (hout : (outSlots v p).card=6) :
    (inSlots v p).card=9 := by
  have hb : ∀ z : Bit,z≠1 ↔ z=0 := by decide
  have h := Finset.card_filter_add_card_filter_not
    (s:=(Finset.univ:Finset I)) (p:=fun i=>p (v i)=1)
  simp only [hb,Finset.card_univ,hI] at h
  change (outSlots v p).card+(inSlots v p).card=15 at h
  omega

/-- Any recoverable weight-six word puts all the types into one small
space and at most one of its parallel translates. -/
theorem parallel_cover (v : I→G) (p : G→+Bit)
    (hI : Fintype.card I=15) (hout : (outSlots v p).card=6)
    (hR : ∀ i,v i≠0 → 4≤(rep v i).card) :
    ∃ (U : AddSubgroup G) (b : G), Nat.card U≤8 ∧ ∀ i,v i∈U ∨ v i+b∈U := by
  classical
  let O := outTypes v p
  let : Fintype {a // a∈O} := inferInstance
  let E := graph v p
  let d (e : Finset {a // a∈O}) := ∑ i∈e,i.val
  have hin := inside_count v p hI hout
  have hEE : E ⊆ edges := Finset.filter_subset _ _
  have hEd : (E.image d).card≤9 := by
    have hh : E.image d⊆inTypes v p := by
      intro x hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp he).2
    exact (Finset.card_le_card hh).trans (Finset.card_image_le.trans_eq hin)
  obtain ⟨hO,h5,h6⟩ := edge_pattern v p hout
    (fun i hi => hR i (fun h => by rw [h,map_zero] at hi; exact zero_ne_one hi))
  obtain ⟨U,hU,hDif⟩ := OutsideDirections.small
    (fun i : {a // a∈O} => i.val) Subtype.val_injective
    (by simpa only [Fintype.card_coe] using hO) E hEE
    (fun h=>h5 (by simpa only [Fintype.card_coe] using h))
    (fun h=>h6 (by simpa only [Fintype.card_coe] using h)) hEd
  have hDiff : ∀ a∈O,∀ b∈O,a+b∈U := fun a ha b hb => hDif ⟨a,ha⟩ ⟨b,hb⟩
  have hOcc := FlatDirectionOccupancy.occupied v p hO h5 h6 U hU hDiff
  have hIn := all_inside v p U hin hDiff hOcc hR
  obtain ⟨b,hb⟩ : ∃ b,b∈O := Finset.card_pos.mp (show 0<(outTypes v p).card by omega)
  refine ⟨U,b,hU,fun i=>?_⟩
  have hbit : ∀ z : Bit,z=0 ∨ z=1 := by decide
  rcases hbit (p (v i)) with h|h
  · exact Or.inl (hIn i h)
  · exact Or.inr (hDiff _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩) _ hb)

#print axioms parallel_cover
end Zaremsky.FlatRankBound
