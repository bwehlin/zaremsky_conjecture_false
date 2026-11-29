import ZaremskyFlatOutsideGraph

namespace Zaremsky.FlatDirectionOccupancy
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.FlatOutsideRecovery Zaremsky.FlatOutsideGraph
open Zaremsky.SixOutsideEdges Zaremsky.CubicNormalForm

variable {I G : Type*} [Fintype I] [DecidableEq G] [AddCommGroup G] [Module Bit G] [Finite G]

private theorem card_missed_edges {T : Type*} [Fintype T] [DecidableEq T]
    (E : Finset (Finset T)) (hM : (↑(edges\E) : Set (Finset T)).PairwiseDisjoint id)
    (S : Finset (Finset T)) (hS : S⊆edges\E) :
    (S.biUnion id).card=2*S.card := by
  have hd : (↑S : Set (Finset T)).PairwiseDisjoint id := fun x hx y hy h =>
    hM (hS hx) (hS hy) h
  rw [Finset.card_biUnion hd]
  have h (e : Finset T) (he : e∈S) : (id e).card=2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp (hS he)).1).2
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

/-- The small affine span must contain at least six occupied inside
types. A nonzero absent direction would require two omitted edges
when there are six outside types; two absent directions need four. -/
theorem occupied (v : I→G) (p : G→+Bit)
    [Fintype {a // a∈outTypes v p}]
    (hO : (outTypes v p).card=5 ∨ (outTypes v p).card=6)
    (h5 : (outTypes v p).card=5 → graph v p=edges)
    (h6 : (outTypes v p).card=6 →
      (↑(edges\graph v p):Set (Finset {a // a∈outTypes v p})).PairwiseDisjoint id)
    (U : AddSubgroup G) [DecidablePred (· ∈ U)] (hU : Nat.card U≤8)
    (hDiff : ∀ a∈outTypes v p,∀ b∈outTypes v p,a+b∈U) :
    6≤((inSlots v p).filter (fun i=>v i∈U)).card := by
  classical
  let O := outTypes v p
  let M := edges\graph v p
  have hO' : O.card=5 ∨ O.card=6 := hO
  obtain ⟨b,hb⟩ : ∃ b,b∈O := Finset.card_pos.mp (show 0<O.card by omega)
  have hn : Nonempty {a // a∈O} := ⟨⟨b,hb⟩⟩
  let := hn
  let : Fintype U := Fintype.ofFinite _
  have hUcard : Fintype.card U=8 := by
    let e : {a // a∈O} → U := fun x => ⟨x.val+b,hDiff _ x.property _ hb⟩
    have hi : Function.Injective e := fun x y h => Subtype.ext (add_right_cancel (congrArg Subtype.val h))
    have h := Fintype.card_le_of_injective e hi
    rw [Fintype.card_coe] at h
    let : Fintype (CubicCoordinates.linearize U) := inferInstanceAs (Fintype U)
    let U' := CubicCoordinates.linearize U
    have hc := Module.card_eq_pow_finrank (K:=Bit) (V:=U')
    rw [ZMod.card] at hc
    change Fintype.card U=2^(Module.finrank Bit U') at hc
    have hUp : Fintype.card U≤8 := by rwa [←Nat.card_eq_fintype_card]
    have hm : Module.finrank Bit U'=3 := by
      by_cases H : Module.finrank Bit U'≤2
      · have H' : (2:Nat)^(Module.finrank Bit U')≤2^2 := pow_le_pow_right₀ (by decide) H
        rw [←hc] at H'
        norm_num at H'
        omega
      by_cases H : 4≤Module.finrank Bit U'
      · have H' : (2:Nat)^4≤2^(Module.finrank Bit U') := pow_le_pow_right₀ (by decide) H
        rw [←hc] at H'
        norm_num at H'
        omega
      omega
    rw [hc,hm]
    decide
  let T (u : G) := O.filter (fun a=>a+u∈O)
  have balance (u : G) (hu : u∈U) : 2*O.card≤8+(T u).card := by
    let shift := O.image (fun a=>a+u)
    have hs : shift.card=O.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
    have head (x : G) (hx : x∈O∪shift) : x+b∈U := by
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hDiff x hx b hb
      obtain ⟨y,hy,hx⟩ := Finset.mem_image.mp hx
      rw [←hx,add_right_comm]
      exact U.add_mem (hDiff y hy b hb) hu
    let f (x : G) : U := if h : x∈O∪shift then ⟨x+b,head x h⟩ else 0
    have hf : (O∪shift).card≤Fintype.card U := by
      have h := Finset.card_le_card_of_injOn f (s:=O∪shift) (t:=Finset.univ)
        (fun _ _ => Finset.mem_univ _) (by
          intro x hx y hy he
          dsimp [f] at he
          change x∈O∪shift at hx
          change y∈O∪shift at hy
          rw [dite_eq_left hx,dite_eq_left hy] at he
          exact add_right_cancel (congrArg Subtype.val he))
      rwa [Finset.card_univ] at h
    have hT : O∩shift=T u := by
      ext x
      simp only [Finset.mem_inter,Finset.mem_filter,T]
      refine and_congr_right (fun _ => ?_)
      constructor
      · intro h
        obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h
        rw [←he,add_assoc,binary_add_self,add_zero]
        exact ha
      · intro h
        exact Finset.mem_image.mpr ⟨x+u,h,by rw [add_assoc,binary_add_self,add_zero]⟩
    have H := Finset.card_union_add_card_inter O shift
    rw [hT,hs] at H
    omega
  let d (e : Finset {a // a∈O}) := ∑ i∈e,i.val
  let Miss (u : G) := M.filter (fun e=>d e=u)
  have miss (u : G) (hne : u≠0) (hNot : u∉inTypes v p) :
      ∀ x∈T u, ∃ a : {a // a∈O}, a.val=x ∧ a∈(Miss u).biUnion id := by
    intro x hx
    obtain ⟨hx,hy⟩ := Finset.mem_filter.mp hx
    let a : {a // a∈O} := ⟨x,hx⟩
    let b : {a // a∈O} := ⟨x+u,hy⟩
    have hab : a≠b := by
      intro he
      have he' : x=x+u := congrArg Subtype.val he
      exact hne (add_left_cancel ((add_zero x).trans he').symm)
    let e : Finset {a // a∈O} := {a,b}
    have he : e∈edges := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hab⟩
    have hd : d e=u := by
      change (∑ i∈({a,b}:Finset {a // a∈O}),i.val)=u
      rw [Finset.sum_insert (by simp [hab]),Finset.sum_singleton]
      change x+(x+u)=u
      rw [←add_assoc,binary_add_self,zero_add]
    have hMissing : e∈M := by
      refine Finset.mem_sdiff.mpr ⟨he,fun hm => ?_⟩
      have H := (Finset.mem_filter.mp hm).2
      change d e∈inTypes v p at H
      rw [hd] at H
      exact hNot H
    exact ⟨a,rfl,Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨hMissing,hd⟩,
      Finset.mem_insert_self _ _⟩⟩
  have miss_card (u : G) (h : u≠0) (hm : u∉inTypes v p) :
      (T u).card≤((Miss u).biUnion id).card := by
    let f (x : G) : {a // a∈O} := if hx : x∈T u then (miss u h hm x hx).choose else Classical.arbitrary _
    have hf (x : G) (hx : x∈T u) : (f x).val=x ∧ f x∈(Miss u).biUnion id := by
      unfold f
      rw [dite_eq_left hx]
      exact (miss u h hm x hx).choose_spec
    exact Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).2)
      (fun x hx y hy he => (hf x hx).1.symm.trans ((congrArg Subtype.val he).trans (hf y hy).1))
  let N : Finset U := (Finset.univ.erase (0:U)).filter (fun a => a.val∉inTypes v p)
  have hN : N.card≤1 := by
    rcases hO' with ho|ho
    · have hm : M=∅ := by change edges\graph v p=∅; rw [h5 ho,Finset.sdiff_self]
      have hh : N=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hu
        have hn' : u.val≠0 := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
        have hS := balance u.val u.property
        have hc := miss_card u.val hn' hn
        have he : Miss u.val=∅ := by simp [Miss,hm]
        have hEmpty : (Miss u.val).biUnion id = ∅ := by simp [he]
        rw [hEmpty,Finset.card_empty] at hc
        omega
      simp [hh]
    · by_cases h : N.card≤1
      · exact h
      exfalso
      obtain ⟨u,hu,w,hw,hn⟩ := Finset.one_lt_card.mp (show 1<N.card by omega)
      have hh (u : U) (hu : u∈N) : 2≤(Miss u.val).card := by
        obtain ⟨hu,hn⟩ := Finset.mem_filter.mp hu
        have hn' : u.val≠0 := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
        have hS := balance u.val u.property
        have hc := miss_card u.val hn' hn
        have had := card_missed_edges _ (h6 ho) (Miss u.val) (Finset.filter_subset _ _)
        rw [had] at hc
        omega
      have hM := card_missed_edges _ (h6 ho) M (by rfl)
      have hMcard := Finset.card_le_univ (M.biUnion id)
      rw [hM,Fintype.card_coe] at hMcard
      change 2*M.card ≤ O.card at hMcard
      have hd : Disjoint (Miss u.val) (Miss w.val) := by
        apply Finset.disjoint_left.mpr
        intro e h₁ h₂
        exact hn (Subtype.ext ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))
      have H := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        : Miss u.val ∪ Miss w.val ⊆ M)
      rw [Finset.card_union_of_disjoint hd] at H
      have hCu := hh u hu
      have hCw := hh w hw
      omega
  let L : Finset U := (Finset.univ.erase (0:U)).filter (fun a => a.val∈inTypes v p)
  have hL : 6≤L.card := by
    have hx := Finset.card_filter_add_card_filter_not
      (s:=Finset.univ.erase (0:U)) (p:=fun a : U => a.val∈inTypes v p)
    change L.card+N.card= _ at hx
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hUcard] at hx
    omega
  have hMaps : L.image Subtype.val ⊆ ((inSlots v p).filter (fun i=>v i∈U)).image v := by
    intro a ha
    obtain ⟨u,hu,hu'⟩ := Finset.mem_image.mp ha
    have hi := (Finset.mem_filter.mp hu).2
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he.symm ▸ u.property⟩,he.trans hu'⟩
  have h := Finset.card_le_card hMaps
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at h
  exact hL.trans (h.trans Finset.card_image_le)

#print axioms occupied
end Zaremsky.FlatDirectionOccupancy
