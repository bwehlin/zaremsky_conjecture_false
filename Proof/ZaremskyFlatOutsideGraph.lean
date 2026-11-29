import ZaremskyFlatOutsideRecovery

namespace Zaremsky.FlatOutsideGraph
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.FlatOutsideRecovery Zaremsky.SixOutsideEdges

variable {I G : Type*} [Fintype I] [DecidableEq G] [AddCommGroup G] [Module Bit G]

noncomputable def repeated (v : I→G) (p : G→+Bit) : Finset G :=
  (outTypes v p).filter (fun a => 2≤((outSlots v p).filter (fun i=>v i=a)).card)

omit [Module Bit G] in
private theorem repeat_count (v : I→G) (p : G→+Bit) :
    (outTypes v p).card+(repeated v p).card≤(outSlots v p).card := by
  classical
  let O := outTypes v p
  let S := outSlots v p
  let f (a : G) := S.filter (fun i=>v i=a)
  have h (a : G) (ha : a∈O) : 1+(if (f a).card≥2 then 1 else 0)≤(f a).card := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha
    have hp : 0<(f a).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
    split <;> omega
  have hsum := Finset.sum_le_sum h
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  exact hsum.trans_eq (Finset.card_eq_sum_card_image v S).symm

omit [Module Bit G] in
private theorem simple_of_not_repeated (v : I→G) (p : G→+Bit) (i : I)
    (hi : p (v i)=1) (h : v i∉repeated v p) :
    ∀ j≠i, v j≠v i := by
  classical
  intro j hj he
  apply h
  have ho : v i∈outTypes v p :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  refine Finset.mem_filter.mpr ⟨ho,?_⟩
  have hs : ({i,j}:Finset I)⊆(outSlots v p).filter (fun j=>v j=v i) := by
    intro k hk
    rw [Finset.mem_filter]
    rw [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> simp [outSlots,he,hi]
  have H := Finset.card_le_card hs
  rw [Finset.card_pair (Ne.symm hj)] at H
  exact H

noncomputable def graph (v : I→G) (p : G→+Bit)
    [Fintype {a // a∈outTypes v p}] : Finset (Finset {a // a∈outTypes v p}) :=
  edges.filter (fun e => (∑ i∈e, i.val)∈inTypes v p)

/-- The graph of realized outside differences is complete on five
distinct types, or on six it is missing only a matching. -/
theorem edge_pattern (v : I→G) (p : G→+Bit) [Fintype {a // a∈outTypes v p}]
    (hn : (outSlots v p).card=6)
    (hR : ∀ i,p (v i)=1 → 4≤(rep v i).card) :
    ((outTypes v p).card=5 ∨ (outTypes v p).card=6) ∧
    ((outTypes v p).card=5 → graph v p=edges) ∧
    ((outTypes v p).card=6 → (↑(edges\graph v p) : Set (Finset {a // a∈outTypes v p})).PairwiseDisjoint id) := by
  classical
  let O := outTypes v p
  let R := repeated v p
  let E := graph v p
  have hRcount := repeat_count v p
  rw [hn] at hRcount
  change O.card+R.card≤6 at hRcount
  have hGet (a : G) (ha : a∈O) : ∃ i,v i=a ∧ p (v i)=1 := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp ha
    exact ⟨i,he,(Finset.mem_filter.mp hi).2⟩
  have partners (a : G) (ha : a∈O) (hr : a∉R) :
      4≤(O.filter (fun b => b≠a ∧ a+b∈inTypes v p)).card := by
    obtain ⟨i,hi,hp⟩ := hGet a ha
    obtain ⟨S,hS,hSub,hIn,hAgain⟩ := outside_partners v p i hp (hR i hp)
    have he : S⊆O.filter (fun b => b≠a ∧ a+b∈inTypes v p) := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨hSub hb,?_,?_⟩
      · intro he
        have H : v i∈S := hi.symm ▸ (he ▸ hb)
        obtain ⟨j,hj,hj'⟩ := hAgain H
        exact simple_of_not_repeated v p i hp (fun he => hr (hi ▸ he)) j hj hj'
      · rw [←hi]; exact hIn _ hb
    exact hS.trans (Finset.card_le_card he)
  have hO₄ : 4≤O.card := by
    have hne : 0<(outSlots v p).card := by omega
    obtain ⟨i,hi⟩ := Finset.card_pos.mp hne
    have hP := (Finset.mem_filter.mp hi).2
    obtain ⟨S,hS,hSub,_,_⟩ := outside_partners v p i hP (hR i hP)
    exact hS.trans (Finset.card_le_card hSub)
  have hO : O.card=5 ∨ O.card=6 := by
    have h : O.card≠4 := by
      intro ho
      obtain ⟨a,ha,haR⟩ := Finset.exists_mem_notMem_of_card_lt_card (show R.card<O.card by omega)
      have H := partners a ha haR
      have H' : (O.filter (fun b => b≠a ∧ a+b∈inTypes v p)).card≤(O.erase a).card :=
        Finset.card_le_card (by
          intro x hx
          obtain ⟨hO,hne,_⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_erase.mpr ⟨hne,hO⟩)
      rw [Finset.card_erase_of_mem ha] at H'
      omega
    omega
  refine ⟨hO,?_,?_⟩
  · intro h5
    have hRsmall : R.card≤1 := by omega
    have hfull (a b : G) (ha : a∈O) (hr : a∉R) (hb' : b∈O) (hne : b≠a) :
        a+b∈inTypes v p := by
      let S := O.filter (fun b => b≠a ∧ a+b∈inTypes v p)
      have hS : S⊆O.erase a := by
        intro x hx
        have h := Finset.mem_filter.mp hx
        exact Finset.mem_erase.mpr ⟨h.2.1,h.1⟩
      have hEq : S=O.erase a := by
        apply Finset.eq_of_subset_of_card_le hS
        rw [Finset.card_erase_of_mem ha]
        have h := partners a ha hr
        change 4≤S.card at h
        change O.card=5 at h5
        omega
      have H : b∈S := hEq.symm ▸ Finset.mem_erase.mpr ⟨hne,hb'⟩
      exact (Finset.mem_filter.mp H).2.2
    apply Finset.Subset.antisymm (Finset.filter_subset _ _)
    intro e he
    obtain ⟨a,b,hab,hr⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
    refine Finset.mem_filter.mpr ⟨he,?_⟩
    rw [hr,Finset.sum_insert (by simp [hab]),Finset.sum_singleton]
    have hne : a.val≠b.val := fun h => hab (Subtype.ext h)
    by_cases Ha : a.val∈R
    · have Hb : b.val∉R := by
        intro H
        have hh := Finset.card_le_card (show ({a.val,b.val}:Finset G)⊆R by
          intro x hx
          rcases Finset.mem_insert.mp hx with h|h
          · rwa [h]
          · rwa [Finset.mem_singleton.mp h])
        rw [Finset.card_pair hne] at hh
        omega
      rw [add_comm]
      exact hfull b.val a.val b.property Hb a.property hne
    · exact hfull a.val b.val a.property Ha b.property hne.symm
  · intro h6
    change O.card=6 at h6
    have hRzero : R.card=0 := by omega
    intro e he f hf hne
    apply Finset.disjoint_left.mpr
    intro a hea hfa
    have he' := Finset.mem_sdiff.mp he
    have hf' := Finset.mem_sdiff.mp hf
    have he₂ := (Finset.mem_powersetCard.mp he'.1).2
    have hf₂ := (Finset.mem_powersetCard.mp hf'.1).2
    have pair (e : Finset {a // a∈O}) (h : e.card=2) (ha : a∈e) :
        ∃ b,b≠a ∧ e={a,b} := by
      have hC : (e.erase a).card=1 := by rw [Finset.card_erase_of_mem ha,h]
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hC
      have hb' : b∈e.erase a := by rw [hb]; exact Finset.mem_singleton_self _
      exact ⟨b,(Finset.mem_erase.mp hb').1,by rw [←Finset.insert_erase ha,hb]⟩
    obtain ⟨b,hb,hEb⟩ := pair e he₂ hea
    obtain ⟨c,hc,hFc⟩ := pair f hf₂ hfa
    have hbc : b≠c := fun h => hne (by rw [hEb,hFc,h])
    have hb' : a.val+b.val∉inTypes v p := by
      intro h
      apply he'.2
      refine Finset.mem_filter.mpr ⟨he'.1,?_⟩
      rw [hEb,Finset.sum_insert (by simp [Ne.symm hb]),Finset.sum_singleton]
      exact h
    have hc' : a.val+c.val∉inTypes v p := by
      intro h
      apply hf'.2
      refine Finset.mem_filter.mpr ⟨hf'.1,?_⟩
      rw [hFc,Finset.sum_insert (by simp [Ne.symm hc]),Finset.sum_singleton]
      exact h
    let S := O.filter (fun b => b≠a.val ∧ a.val+b∈inTypes v p)
    have hS : 4≤S.card := partners a.val a.property (by
      intro h
      have H := Finset.card_pos.mpr ⟨_,h⟩
      omega)
    have hSub : S⊆O\{a.val,b.val,c.val} := by
      intro x hx
      have H := Finset.mem_filter.mp hx
      refine Finset.mem_sdiff.mpr ⟨H.1,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      intro hh
      rcases hh with h|h|h
      · exact H.2.1 h
      · exact hb' (h ▸ H.2.2)
      · exact hc' (h ▸ H.2.2)
    have hU : ({a.val,b.val,c.val}:Finset G)⊆O := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact a.property
      · exact b.property
      · exact c.property
    have hC : ({a.val,b.val,c.val}:Finset G).card=3 := by
      have h₁ : a.val≠b.val := fun h => hb (Subtype.ext h.symm)
      have h₂ : a.val≠c.val := fun h => hc (Subtype.ext h.symm)
      have h₃ : b.val≠c.val := fun h => hbc (Subtype.ext h)
      rw [Finset.card_insert_of_notMem (by simp [h₁,h₂]),Finset.card_pair h₃]
    have hl := Finset.card_le_card hSub
    rw [Finset.card_sdiff_of_subset hU,hC,h6] at hl
    omega

#print axioms edge_pattern
end Zaremsky.FlatOutsideGraph
