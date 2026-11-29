import ZaremskyTwoChecks

namespace Zaremsky.EvenPairSpan
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.EvenShell Zaremsky.QuadraticWeight Zaremsky.CubicNormalForm

variable {I : Type*} [Fintype I] [DecidableEq I]

def e (i : I) : I→Bit := Pi.single i 1
def pair (i j : I) : I→Bit := e i+e j

private theorem sum_e (i : I) : sumBit I (e i)=1 := by
  change (∑ j,e i j)=1
  simp [e,Pi.single_apply]

private theorem basis_expansion (f : I→Bit) : (∑ i,f i • e i)=f := by
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,e,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

private theorem g_expand (g : (I→Bit)→ₗ[Bit] Bit) (f : I→Bit) :
    g f=∑ i,f i*g (e i) := by
  have H := congrArg g (basis_expansion f)
  rw [map_sum] at H
  have P (i : I) : g (f i • e i)=f i*g (e i) := by rw [map_smul,smul_eq_mul]
  simpa only [P] using H.symm

private theorem binary_cases (b : Bit) : b=0 ∨ b=1 := (by decide : ∀ b : Bit,b=0 ∨ b=1) b

omit [DecidableEq I] in
private theorem card_charge (f : I→Bit) : sumBit I f=(weight f:Bit) := by
  have he (i : I) : f i=if f i=1 then 1 else 0 := by rcases binary_cases (f i) with h|h <;> simp [h]
  change (∑ i,f i)=_
  unfold weight
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using he i

private def marked (g : (I→Bit)→ₗ[Bit] Bit) (f : I→Bit) (b : Bit) : Finset I :=
  Finset.univ.filter (fun i=>f i=1 ∧ g (e i)=b)

private theorem marked1 (g : (I→Bit)→ₗ[Bit] Bit) (f : I→Bit) :
    g f = ((marked g f 1).card:Bit) := by
  rw [g_expand]
  unfold marked
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rcases binary_cases (f i) with h|h <;> rcases binary_cases (g (e i)) with h'|h' <;> simp [h,h']

private theorem marked_parity (g : (I→Bit)→ₗ[Bit] Bit) (f : I→Bit)
    (h₁ : sumBit I f=0) (h₂ : g f=0) (b : Bit) :
    (marked g f b).card%2=0 := by
  have hC := card_charge f
  rw [h₁] at hC
  have hc := (ZMod.natCast_eq_natCast_iff' _ 0 2).mp hC.symm
  have hG := marked1 g f
  rw [h₂] at hG
  have hg := (ZMod.natCast_eq_natCast_iff' _ 0 2).mp hG.symm
  rcases binary_cases b with rfl|rfl
  · have he : Finset.univ.filter (fun i=>f i=1)=marked g f 0∪marked g f 1 := by
      ext i
      simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
      constructor
      · intro h
        rcases binary_cases (g (e i)) with h'|h'
        · exact Or.inl ⟨h,h'⟩
        · exact Or.inr ⟨h,h'⟩
      · rintro (h|h) <;> exact h.1
    have hd : Disjoint (marked g f 0) (marked g f 1) := Finset.disjoint_left.mpr (by
      intro i h h'
      have H := (Finset.mem_filter.mp h).2.2
      rw [(Finset.mem_filter.mp h').2.2] at H
      exact one_ne_zero H)
    have H := congrArg Finset.card he
    rw [Finset.card_union_of_disjoint hd] at H
    change weight f=(marked g f 0).card+(marked g f 1).card at H
    omega
  · exact hg

theorem pair_weight (i j : I) (h : i≠j) : weight (pair i j)=2 := by
  have he : Finset.univ.filter (fun k=>pair i j k=1)=({i,j}:Finset I) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    by_cases h₁ : k=i
    · subst k
      simp [pair,e,Pi.single_apply,h,Ne.symm h]
    by_cases h₂ : k=j
    · subst k
      simp [pair,e,Pi.single_apply,h₁,h]
    simp [pair,e,Pi.single_apply,h₁,h₂]
  change (Finset.univ.filter _).card=2
  rw [he,Finset.card_pair h]

/-- Binary codes of codimension at most two inside the ambient
coordinate space, with the even constraint, are spanned by pairs. -/
theorem span_pairs [Nonempty I] (H : Submodule Bit (I→Bit))
    (he : H≤LinearMap.ker (sumBit I))
    (hd : Fintype.card I≤Module.finrank Bit H+2) :
    Submodule.span Bit {f | f∈H ∧ weight f=2}=H := by
  classical
  obtain ⟨g,hg⟩ := TwoChecks.cut H he hd
  let P := Submodule.span Bit {f | f∈H ∧ weight f=2}
  change P=H
  apply le_antisymm (Submodule.span_le.mpr (fun x (hx : x ∈ {f | f∈H ∧ weight f=2})=>hx.1))
  have hStrong : ∀ k : Nat,∀ f : I→Bit,weight f=k → f∈H → f∈P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro f hf hMem
      by_cases hz : f=0
      · rw [hz]; exact P.zero_mem
      have hOne : ∃ i,f i=1 := by
        apply Classical.byContradiction
        intro h
        apply hz
        funext i
        exact (binary_cases (f i)).resolve_right (fun he=>h ⟨i,he⟩)
      obtain ⟨i,hi⟩ := hOne
      let b := g (e i)
      let D := marked g f b
      have hiD : i∈D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,rfl⟩
      have hp := marked_parity g f (hg f |>.mp hMem).1 (hg f |>.mp hMem).2 b
      change D.card%2=0 at hp
      have hpos := Finset.card_pos.mpr ⟨i,hiD⟩
      obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({i}:Finset I).card<D.card by simp; omega)
      have hij : i≠j := fun h=>hj' (Finset.mem_singleton.mpr h.symm)
      have hj₁ : f j=1 := (Finset.mem_filter.mp hj).2.1
      have hj₂ : g (e j)=b := (Finset.mem_filter.mp hj).2.2
      let u := pair i j
      have hu : u∈H := by
        apply (hg u).mpr
        constructor
        · change sumBit I (e i+e j)=0
          rw [map_add,sum_e,sum_e]
          decide
        · change g (e i+e j)=0
          rw [map_add,hj₂]
          exact binary_add_self b
      let T := Finset.univ.filter (fun x=>f x=1)
      let S := Finset.univ.filter (fun x=>(f+u) x=1)
      have hiT : i∈T := by simp [T,hi]
      have hiS : i∉S := by
        simp [S,u,pair,e,Pi.single_apply,hi,hij,Ne.symm hij,show (1:Bit)+1=0 by decide]
      have hST : S⊆T := by
        intro x hx
        by_cases h₁ : x=i
        · subst x; exact (hiS hx).elim
        by_cases h₂ : x=j
        · subst x; simp [T,hj₁]
        have HH := (Finset.mem_filter.mp hx).2
        change f x+((e i) x+(e j) x)=1 at HH
        have ht : f x=1 := by simpa [e,Pi.single_apply,h₁,h₂] using HH
        simp [T,ht]
      have hLt : S.card<T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hST,fun he=>hiS (he.symm ▸ hiT)⟩)
      have hBelow : weight (f+u)<k := hLt.trans_eq hf
      have hP := ih (weight (f+u)) hBelow (f+u) rfl (H.add_mem hMem hu)
      have huP : u∈P := Submodule.subset_span ⟨hu,pair_weight i j hij⟩
      have H := P.add_mem hP huP
      rw [add_assoc,binary_add_self,add_zero] at H
      exact H
  exact fun f hf=>hStrong (weight f) f rfl hf

#print axioms span_pairs
end Zaremsky.EvenPairSpan
