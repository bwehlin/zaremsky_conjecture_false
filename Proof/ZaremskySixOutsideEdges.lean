import ZaremskyThirtyTwoReduction

namespace Zaremsky.SixOutsideEdges
open scoped BigOperators

variable {I D : Type*} [Fintype I] [DecidableEq I] [DecidableEq D]

abbrev Edge := Finset I
def edges : Finset (Edge (I:=I)) := Finset.univ.powersetCard 2

omit [DecidableEq I] in
private theorem edge_card {e : Finset I} (h : e∈edges) : e.card=2 :=
  (Finset.mem_powersetCard.mp h).2

/-- Six distinct outside labels cannot realize only nine inside
differences if the omitted edges are a matching and all collisions
come from a single four-point affine relation. -/
theorem no_small_image (E : Finset (Finset I)) (hI : Fintype.card I=6) (hE : E⊆edges)
    (d : Finset I→D) (A : Finset I) (hA : A.card=4)
    (hM : (↑(edges \ E) : Set (Finset I)).PairwiseDisjoint id)
    (hColl : ∀ x∈E, ∀ y∈E, x≠y → d x=d y → x⊆A ∧ y⊆A ∧ Disjoint x y) :
    10≤(E.image d).card := by
  classical
  let M : Finset (Finset I) := edges \ E
  let V := E.image d
  have he : (edges (I:=I)).card=15 := by
    rw [edges,Finset.card_powersetCard,Finset.card_univ,hI]
    decide
  have hm : M.card+E.card=15 := (Finset.card_sdiff_add_card_eq_card hE).trans he
  have h2m : (M.biUnion id).card=2*M.card := by
    rw [Finset.card_biUnion hM]
    have he (e : Finset I) (he : e∈M) : (id e).card=2 := edge_card (Finset.mem_sdiff.mp he).1
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hm' : M.card≤3 := by
    have h := Finset.card_le_univ (M.biUnion id)
    rw [h2m,hI] at h
    omega
  let f (b : D) := E.filter (fun e => d e=b)
  have hpos (b : D) (hb : b∈V) : 0<(f b).card := by
    obtain ⟨e,he,hd⟩ := Finset.mem_image.mp hb
    exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hd⟩⟩
  have hmax (b : D) : (f b).card≤2 := by
    by_cases H : (f b).card≤1
    · omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1<(f b).card by omega)
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxy' := hColl x hx'.1 y hy'.1 hxy (hx'.2.trans hy'.2.symm)
    have heq (z : Finset I) (hz : z∈f b) (hne : x≠z) : x∪z=A := by
      have hz' := Finset.mem_filter.mp hz
      obtain ⟨hxa,hza,hd⟩ := hColl x hx'.1 z hz'.1 hne (hx'.2.trans hz'.2.symm)
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset hxa hza)
      rw [Finset.card_union_of_disjoint hd,edge_card (hE hx'.1),edge_card (hE hz'.1),hA]
    have H' : f b⊆{x,y} := by
      intro z hz
      by_cases hc : z=x
      · simp [hc]
      have hz' := Finset.mem_filter.mp hz
      have hd := (hColl x hx'.1 z hz'.1 (Ne.symm hc) (hx'.2.trans hz'.2.symm)).2.2
      have he : x∪z=x∪y := (heq z hz (Ne.symm hc)).trans (heq y hy hxy).symm
      have hh : z=y := by
        ext j
        have hZ := Finset.disjoint_left.mp hd
        have hY := Finset.disjoint_left.mp hxy'.2.2
        constructor
        · intro hzj
          have hj : j∈x∪y := he ▸ (Finset.mem_union_right _ hzj)
          exact (Finset.mem_union.mp hj).resolve_left (fun H => hZ H hzj)
        · intro hyj
          have hj : j∈x∪z := he.symm ▸ (Finset.mem_union_right _ hyj)
          exact (Finset.mem_union.mp hj).resolve_left (fun H => hY H hyj)
      simp [hh]
    have hh := Finset.card_le_card H'
    rw [Finset.card_pair hxy] at hh
    exact hh
  let D₂ := V.filter (fun b => (f b).card=2)
  have htotal : E.card=V.card+D₂.card := by
    have H := Finset.card_eq_sum_card_image d E
    change E.card=∑ b ∈ V,(f b).card at H
    rw [H]
    have he (b : D) (hb : b∈V) : (f b).card=1+(if (f b).card=2 then 1 else 0) := by
      have h := hpos b hb
      have hh := hmax b
      split <;> omega
    rw [Finset.sum_congr rfl he]
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,←Finset.sum_filter,D₂]
    rfl
  let E₂ := D₂.biUnion f
  have hE₂ : E₂.card=2*D₂.card := by
    have hd : (↑D₂ : Set D).PairwiseDisjoint f := by
      intro b hb c hc hbc
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact hbc ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
    rw [Finset.card_biUnion hd]
    have h (b : D) (hb : b∈D₂) : (f b).card=2 := (Finset.mem_filter.mp hb).2
    rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,mul_comm]
    rfl
  have hsub₂ : E₂⊆A.powersetCard 2 := by
    intro e he
    obtain ⟨b,hb,he⟩ := Finset.mem_biUnion.mp he
    have he' := Finset.mem_filter.mp he
    have hh : (f b).card=2 := (Finset.mem_filter.mp hb).2
    have hr : ({e} : Finset (Finset I)).card<(f b).card := by simp [hh]
    obtain ⟨v,hv,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hr
    have hv' := Finset.mem_filter.mp hv
    have hne' : e≠v := fun hh => hne (Finset.mem_singleton.mpr hh.symm)
    exact Finset.mem_powersetCard.mpr
      ⟨(hColl e he'.1 v hv'.1 hne' (he'.2.trans hv'.2.symm)).1,edge_card (hE he'.1)⟩
  have ha : (A.powersetCard 2).card=6 := by rw [Finset.card_powersetCard,hA]; decide
  have hg := Finset.card_le_card hsub₂
  rw [hE₂,ha] at hg
  by_cases hV : 10≤V.card
  · exact hV
  exfalso
  have hV' : V.card<10 := by omega
  have hD : D₂.card=3 := by omega
  have hEq : E₂=A.powersetCard 2 := Finset.eq_of_subset_of_card_le hsub₂ (by rw [hE₂,hD,ha])
  have hE₂E : E₂⊆E := fun e he => by
    obtain ⟨b,_,he⟩ := Finset.mem_biUnion.mp he
    exact (Finset.mem_filter.mp he).1
  have H (e : Finset I) (he : e∈M) : ∃ j, j∈e ∧ j∉A := by
    by_contra! h
    have hsub : e⊆A := h
    have he' := Finset.mem_sdiff.mp he
    have hh : e∈A.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hsub,edge_card he'.1⟩
    exact he'.2 (hE₂E (hEq.symm ▸ hh))
  let : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let pick (e : Finset I) := if h : e∈M then (H e h).choose else Classical.arbitrary I
  have hMemb (e : Finset I) (he : e∈M) : pick e∈e ∧ pick e∉A := by
    unfold pick
    rw [dite_eq_left he]
    exact (H e he).choose_spec
  have hle : M.card≤(Finset.univ\A).card :=
    Finset.card_le_card_of_injOn pick (fun e he =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(hMemb e he).2⟩) (by
        intro x hx y hy h
        by_cases hne : x=y
        · exact hne
        exfalso
        have hd := Finset.disjoint_left.mp (hM hx hy hne)
        exact hd (hMemb x hx).1 (h ▸ (hMemb y hy).1))
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A),Finset.card_univ,hI,hA] at hle
  omega

#print axioms no_small_image
end Zaremsky.SixOutsideEdges
