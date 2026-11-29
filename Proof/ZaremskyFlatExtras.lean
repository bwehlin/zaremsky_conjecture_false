import ZaremskyFlatTypeRange
import ZaremskyTernaryBlocks

namespace Zaremsky.FlatExtras
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatTypeCounts Zaremsky.FlatTypeRange Zaremsky.FlatTypeIncidence
open Zaremsky.TernaryModel Zaremsky.TernaryBlocks
open scoped BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

def multiplicity (v : Index→G) (a : G) : Nat := (Finset.univ.filter (fun i=>v i=a)).card

omit [AddCommGroup G] [Module Bit G] [Fintype G] in
theorem multiplicity_positive (v : Index→G) (a : G) :
    0<multiplicity v a ↔ ∃ i,v i=a := by
  rw [multiplicity,Finset.card_pos]
  simp [Finset.Nonempty]

omit [AddCommGroup G] [Module Bit G] [Fintype G] in
theorem multiplicity_one (v : Index→G) (a : G) :
    multiplicity v a=1 ↔ ∃ i,v i=a ∧ (∀ j,v j=a→j=i) := by
  rw [multiplicity,Finset.card_eq_one]
  constructor
  · rintro ⟨i,hi⟩
    have H (j : Index) : v j=a ↔ j=i := by
      calc
        v j=a ↔ j∈Finset.univ.filter (fun k=>v k=a) := by simp
        _ ↔ j=i := by rw [hi]; simp
    exact ⟨i,(H i).mpr rfl,fun j=> (H j).mp⟩
  · rintro ⟨i,hi,hj⟩
    refine ⟨i,?_⟩
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    exact ⟨hj j,fun e=>e.symm ▸ hi⟩

omit [AddCommGroup G] [Module Bit G] [Fintype G] in
theorem multiplicity_repeated (v : Index→G) (a : G) :
    2≤multiplicity v a ↔ ∃ i j,i≠j ∧ v i=a ∧ v j=a := by
  change 1<(Finset.univ.filter (fun i=>v i=a)).card ↔ _
  rw [Finset.one_lt_card]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,hi,j,hj,h⟩=>⟨i,j,h,hi,hj⟩,fun ⟨i,j,h,hi,hj⟩=>⟨i,hi,j,hj,h⟩⟩

theorem size_eq (M : Model G R) (i : Index) (a : G) (h : a≠M.v i) :
    size M i a=multiplicity M.v a := by
  classical
  let L := (Finset.univ.filter (fun j : Off i=>M.v j.val=a))
  let U := Finset.univ.filter (fun j : Index=>M.v j=a)
  have he : L.map (Function.Embedding.subtype (fun j : Index=>j≠i))=U := by
    ext j
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,
      Function.Embedding.subtype_apply,L,U]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact hk
    · intro hj
      exact ⟨⟨j,fun e=>h (e ▸ hj).symm⟩,hj,rfl⟩
  change L.card=U.card
  rw [←he,Finset.card_map]

/-- Choosing one slot of each occupied nonzero type leaves a small multiset
of extra types. It remembers multiplicities and its sum equals the missing-type sum. -/
theorem exists_extras (M : Model G R) :
    ∃ E : Multiset G, E.card+(occupied M.v).card=15 ∧
      E.sum=(∑ a∈missed M.v,a) ∧
      (∀ a,multiplicity M.v a=(if a∈occupied M.v then 1 else 0)+E.count a) := by
  classical
  let O := occupied M.v
  let S := {a // a∈O}
  have hu (a : S) : ∃ j,M.v j=a.val := ((occupied_mem _ _).mp a.property).2
  let u (a : S) : Index := (hu a).choose
  have htrue (a : S) : M.v (u a)=a.val := (hu a).choose_spec
  have hInj : Function.Injective u := by
    intro a b h
    apply Subtype.ext
    rw [←htrue a,←htrue b,h]
  let U := (Finset.univ:Finset S).image u
  let X := Finset.univ\U
  have hUc : U.card=O.card := by rw [Finset.card_image_of_injective _ hInj,Finset.card_univ,Fintype.card_coe]
  have hCard : X.card+O.card=15 := by
    rw [←hUc]
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)).trans (by decide)
  refine ⟨X.val.map M.v,?_ ,?_ ,?_⟩
  · rw [Multiset.card_map]; exact hCard
  · change (∑ j∈X,M.v j)=_
    have hSumU : (∑ j∈U,M.v j)=∑ a∈O,a := by
      dsimp [U]
      rw [Finset.sum_image (fun a _ b _ h=>hInj h)]
      simp only [htrue]
      exact (Finset.sum_subtype O (fun _=>Iff.rfl) (fun x : G=>x)).symm
    have hX := Finset.sum_sdiff (f:=M.v) (Finset.subset_univ U)
    rw [M.sum_v,hSumU] at hX
    have hMiss := Finset.sum_sdiff (f:=id) (show O⊆(Finset.univ:Finset G).erase 0 from by
      intro a ha; exact Finset.mem_erase.mpr ⟨((occupied_mem _ _).mp ha).1,Finset.mem_univ _⟩)
    have he := Finset.sum_erase_add (Finset.univ:Finset G) id (Finset.mem_univ 0)
    simp only [id_eq,add_zero,sum_all_zero M.countG] at hMiss he
    rw [he] at hMiss
    change (∑ j∈X,M.v j)+ (∑ a∈O,a)=0 at hX
    change (∑ j∈X, M.v j)=(∑ a∈missed M.v,a)
    exact add_right_cancel (hX.trans hMiss.symm)
  · intro a
    let f (j : Index) := if M.v j=a then (1:Nat) else 0
    have hSplit := Finset.sum_sdiff (f:=f) (Finset.subset_univ U)
    have hU : (∑ j∈U,f j)=if a∈O then 1 else 0 := by
      dsimp [U]
      rw [Finset.sum_image (fun a _ b _ h=>hInj h)]
      have hfun (x : S) : f (u x)=if x.val=a then 1 else 0 := by simp [f,htrue]
      simp only [hfun]
      rw [←Finset.sum_subtype O (fun _=>Iff.rfl) (fun x=>if x=a then (1:Nat) else 0)]
      simp
    have hX : (X.val.map M.v).count a=∑ j∈X,f j := by
      rw [Multiset.count_eq_card_filter_eq,Multiset.filter_map,Multiset.card_map]
      have hEq : (X.filter (fun j=>a=M.v j)).card=(X.filter (fun j=>M.v j=a)).card := by
        exact congrArg Finset.card (Finset.filter_congr (fun _ _=>eq_comm))
      change (X.filter (fun j=>a=M.v j)).card=_
      rw [hEq]
      simp only [f,Finset.sum_boole,Nat.cast_id]
    have hAll : multiplicity M.v a=∑ j,f j := by simp [multiplicity, f, Finset.sum_boole]
    rw [hX,hAll,←hSplit,hU,add_comm]

#print axioms exists_extras
end Zaremsky.FlatExtras
