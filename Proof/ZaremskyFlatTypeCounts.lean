import ZaremskyTernaryModel

namespace Zaremsky.FlatTypeCounts
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatOutsideRecovery Zaremsky.TernaryModel

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {G : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G]

def occupied (v : Index→G) : Finset G := (Finset.univ.image v).erase 0
def missed (v : Index→G) : Finset G := (Finset.univ.erase 0)\occupied v

omit [Module Bit G] [Fintype G] in
theorem occupied_mem (v : Index→G) (a : G) : a∈occupied v ↔ a≠0 ∧ ∃ i,v i=a := by
  simp [occupied]

omit [Module Bit G] in
theorem missed_mem (v : Index→G) (a : G) : a∈missed v ↔ a≠0 ∧ ∀ i,v i≠a := by
  classical
  simp [missed,occupied_mem,not_exists,and_imp]
  tauto

def ordinary (v : Index→G) (d : G) : Finset G :=
  (occupied v).filter (fun a=>a+d∈occupied v)

def missing_hits (v : Index→G) (d : G) : Finset G :=
  (missed v).filter (fun a=>a+d∈missed v)

def extra (v : Index→G) (d : G) : Prop :=
  (∃ z,v z=0) ∧ ∃ i j,i≠j ∧ v i=d ∧ v j=d

noncomputable def extraBit (v : Index→G) (d : G) : Nat := by
  classical
  exact if extra v d then 1 else 0

omit [Fintype G] [DecidableEq G] in
private theorem flip (a d : G) : a+d+d=a := by rw [add_assoc,binary_add_self,add_zero]

omit [Fintype G] in
theorem endpoints (v : Index→G) (i : Index) (hi : v i≠0) :
    2*(rep v i).card=(ordinary v (v i)).card+2*extraBit v (v i) := by
  classical
  let d := v i
  let f : {j : Index // j≠i}→G := fun j=>v j.val
  let U := Finset.univ.image f
  let E := U.filter (fun a=>a+d∈U)
  let O := ordinary v d
  have h1 := TypeRecovery.reps_double f d (binary_add_self d) hi
  have hEq : 2*(rep v i).card=E.card := by
    unfold rep
    convert h1 using 4
  have hExtra : extra v d ↔ 0∈U ∧ d∈U := by
    constructor
    · rintro ⟨⟨z,hz⟩,j,k,hjk,hj,hk⟩
      have hz' : z≠i := fun h=>hi (h ▸ hz)
      refine ⟨Finset.mem_image.mpr ⟨⟨z,hz'⟩,Finset.mem_univ _,hz⟩,?_⟩
      by_cases he : j=i
      · exact Finset.mem_image.mpr ⟨⟨k,fun h=>hjk (he.trans h.symm)⟩,Finset.mem_univ _,hk⟩
      · exact Finset.mem_image.mpr ⟨⟨j,he⟩,Finset.mem_univ _,hj⟩
    · rintro ⟨h0,hd⟩
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h0
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hd
      exact ⟨⟨z.val,hz⟩,j.val,i,j.property,hj,rfl⟩
  have hOrd (a : G) (ha : a≠0) (hd : a≠d) : a∈E ↔ a∈O := by
    have ha' : a+d≠0 := fun h=>hd (by have H := congrArg (·+d) h; change a+d+d=0+d at H; rwa [flip,zero_add] at H)
    have hd' : a+d≠d := fun h=>ha (add_right_cancel (h.trans (zero_add d).symm))
    change a∈U.filter (fun a=>a+d∈U) ↔ a∈(occupied v).filter (fun a=>a+d∈occupied v)
    rw [Finset.mem_filter,Finset.mem_filter,occupied_mem,occupied_mem]
    constructor
    · rintro ⟨h₁,h₂⟩
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₁
      obtain ⟨k,_,hk⟩ := Finset.mem_image.mp h₂
      exact ⟨⟨ha,j.val,hj⟩,⟨ha',k.val,hk⟩⟩
    · rintro ⟨⟨_,j,hj⟩,⟨_,k,hk⟩⟩
      refine ⟨Finset.mem_image.mpr ⟨⟨j,?_⟩,Finset.mem_univ _,hj⟩,
        Finset.mem_image.mpr ⟨⟨k,?_⟩,Finset.mem_univ _,hk⟩⟩
      · exact fun h=>hd (hj.symm.trans (congrArg v h))
      · exact fun h=>hd' (hk.symm.trans (congrArg v h))
  have hO0 : (0:G)∉O := by
    intro h
    exact ((occupied_mem _ _).mp (Finset.mem_filter.mp h).1).1 rfl
  have hOd : d∉O := by
    intro h
    have H := ((occupied_mem _ _).mp (Finset.mem_filter.mp h).2).1
    exact H (binary_add_self d)
  have hE0 : (0:G)∈E ↔ extra v d := by
    simp only [E,Finset.mem_filter,zero_add,hExtra]
  have hEd : d∈E ↔ extra v d := by
    simp only [E,Finset.mem_filter,binary_add_self,hExtra,and_comm]
  rw [hEq]
  by_cases h : extra v d
  · have H : E=O∪{0,d} := by
      ext a
      by_cases ha : a=0
      · subst a; simp [hE0,h]
      by_cases hd : a=d
      · subst a; simp [hEd,h]
      simpa [ha,hd] using hOrd a ha hd
    have hDis : Disjoint O ({0,d}:Finset G) := Finset.disjoint_left.mpr (by
      intro a ha hb
      rw [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl|rfl
      · exact hO0 ha
      · exact hOd ha)
    change E.card=O.card+2*extraBit v d
    rw [H,Finset.card_union_of_disjoint hDis,Finset.card_pair (Ne.symm hi)]
    simp [extraBit,h]
  · have H : E=O := by
      ext a
      by_cases ha : a=0
      · subst a; simp [hE0,h,hO0]
      by_cases hd : a=d
      · subst a; simp [hEd,h,hOd]
      exact hOrd a ha hd
    change E.card=O.card+2*extraBit v d
    rw [H]
    simp [extraBit,h]

#print axioms endpoints
end Zaremsky.FlatTypeCounts
