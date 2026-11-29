import ZaremskyCoveredMoments

namespace Zaremsky.QuarterArray
open scoped BigOperators

abbrev Row := Fin 24
abbrev Col := Fin 15

/-- The normalized list of twenty-four quarter-unit samples. -/
structure Law where
  y : Row → Col → Int
  sign : ∀ r i, y r i = 1 ∨ y r i = -1
  s : Int
  product : ∀ r, (∏ i, y r i)=s
  first : ∀ i, (∑ r, y r i)=4
  triple : ∀ i j k, i≠j → i≠k → j≠k → (∑ r, y r i*y r j*y r k)=0
  pairRange : ∀ i j, i≠j → ∃ q : Int, -5≤q ∧ q≤5 ∧ q%2=1 ∧
    (∑ r, y r i*y r j)=4*q

def Law.good (L : Law) (i j : Col) : Prop := i≠j ∧ (∑ r,L.y r i*L.y r j)=20
def Law.covered (L : Law) (i : Col) : Prop := ∃ j, L.good i j
def Law.separating (L : Law) (i j : Col) : Finset Row := Finset.univ.filter (fun r => L.y r i≠L.y r j)
def Law.singleton (L : Law) (r : Row) (i : Col) : Prop :=
  L.y r i= -1 ∧ ∀ j, j≠i → L.y r j=1

theorem Law.good_symm (L : Law) {i j : Col} (h : L.good i j) : L.good j i :=
  ⟨h.1.symm, by simpa only [mul_comm] using h.2⟩

theorem Law.sep_count (L : Law) (i j : Col) :
    (∑ r, L.y r i*L.y r j)=24-2*(L.separating i j).card := by
  have h (r : Row) : L.y r i*L.y r j =
      1-2*(if L.y r i≠L.y r j then (1:Int) else 0) := by
    rcases L.sign r i with h|h <;> rcases L.sign r j with h'|h' <;> simp [h,h']
  rw [Finset.sum_congr rfl (fun r _ => h r)]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one]
  have ha : (∑ r : Row, if L.y r i≠L.y r j then (1:Int) else 0)=(L.separating i j).card := by
    simp [Law.separating,Finset.sum_ite]
  rw [ha]
  rfl

theorem Law.separating_sum (L : Law) (i j k : Col) :
    2*(∑ r ∈ L.separating i j, L.y r k) =
      (∑ r, L.y r k)-(∑ r, L.y r i*L.y r j*L.y r k) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Law.separating, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  rcases L.sign r i with h|h <;> rcases L.sign r j with h'|h' <;> simp [h,h'] <;> ring

theorem Law.separating_coordinates (L : Law) (i j : Col) :
    (∑ r ∈ L.separating i j, L.y r i)=0 := by
  have h (r : Row) : L.y r i*L.y r j*L.y r i=L.y r j := by
    rcases L.sign r i with h|h <;> rw [h] <;> ring
  have hs := L.separating_sum i j i
  simp only [h,L.first] at hs
  omega

theorem Law.good_singletons (L : Law) {i j : Col} (h : L.good i j) :
    (∃! r, L.singleton r i) ∧ (∃! r, L.singleton r j) := by
  have hc : (L.separating i j).card = 2 := by
    have he := L.sep_count i j
    rw [h.2] at he
    omega
  have hother (r : Row) (hr : r ∈ L.separating i j)
      (k : Col) (hki : k≠i) (hkj : k≠j) : L.y r k=1 := by
    have hs := L.separating_sum i j k
    rw [L.first,L.triple i j k h.1 hki.symm hkj.symm] at hs
    have hz (r' : Row) : 0 ≤ 1-L.y r' k := by rcases L.sign r' k with h|h <;> omega
    have ht : (∑ r' ∈ L.separating i j, (1-L.y r' k))=0 := by
      simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,hc]
      omega
    have hb := Finset.single_le_sum (fun r' _ => hz r') hr
    rw [ht] at hb
    exact le_antisymm (by have := hz r; omega) (by omega)
  rcases Finset.card_eq_two.mp hc with ⟨a,b,hab,he⟩
  have ha : a ∈ L.separating i j := by rw [he]; simp
  have hb : b ∈ L.separating i j := by rw [he]; simp
  have hsum := L.separating_coordinates i j
  rw [he,Finset.sum_insert (by simpa using hab),Finset.sum_singleton] at hsum
  have hsep (r : Row) (hr : r ∈ L.separating i j) : L.y r i ≠ L.y r j :=
    (Finset.mem_filter.mp hr).2
  have hrow (r : Row) (hr : r ∈ L.separating i j) :
      L.singleton r i ∨ L.singleton r j := by
    have hh := hsep r hr
    rcases L.sign r i with hi|hi
    · have hj : L.y r j= -1 := by rcases L.sign r j with hj|hj <;> omega
      refine Or.inr ⟨hj,?_⟩
      intro k hk
      by_cases hki : k=i
      · rwa [hki]
      · exact hother r hr k hki hk
    · have hj : L.y r j=1 := by rcases L.sign r j with hj|hj <;> omega
      refine Or.inl ⟨hi,?_⟩
      intro k hk
      by_cases hkj : k=j
      · rwa [hkj]
      · exact hother r hr k hk hkj
  have huniq : ∀ c d : Col, c≠d → ∀ a b : Row,
      (L.separating i j = {a,b}) → L.singleton a c → L.singleton b d →
      ((c=i ∧ d=j) ∨ (c=j ∧ d=i)) → ∃! r,L.singleton r c := by
    intro c d hcd a b hab hac hbd hc
    refine ⟨a,hac,?_⟩
    intro r hr
    have hmem : r ∈ L.separating i j := by
      simp only [Law.separating,Finset.mem_filter,Finset.mem_univ,true_and]
      rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [hr.1,hr.2 _ hcd.symm]; decide
      · rw [hr.1,hr.2 _ hcd.symm]; decide
    rw [hab,Finset.mem_insert,Finset.mem_singleton] at hmem
    rcases hmem with h|rfl
    · exact h
    · have hh := hbd.2 c hcd
      have hh' := hr.1
      omega
  rcases hrow a ha with ha'|ha' <;> rcases hrow b hb with hb'|hb'
  · exfalso
    have := ha'.1
    have := hb'.1
    omega
  · exact ⟨huniq i j h.1 a b he ha' hb' (Or.inl ⟨rfl,rfl⟩),
      huniq j i h.1.symm b a (he.trans (Finset.pair_comm a b)) hb' ha' (Or.inr ⟨rfl,rfl⟩)⟩
  · exact ⟨huniq i j h.1 b a (he.trans (Finset.pair_comm a b)) hb' ha' (Or.inl ⟨rfl,rfl⟩),
      huniq j i h.1.symm a b he ha' hb' (Or.inr ⟨rfl,rfl⟩)⟩
  · exfalso
    have := ha'.2 i h.1
    have := hb'.2 i h.1
    omega

theorem Law.sign_of_covered (L : Law) {i : Col} (h : L.covered i) : L.s = -1 := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨r,hr,_⟩ := (L.good_singletons hj).1
  have he := Finset.prod_erase_mul (Finset.univ : Finset Col) (L.y r) (Finset.mem_univ i)
  rw [L.product,hr.1] at he
  have H : (∏ j ∈ (Finset.univ : Finset Col).erase i, L.y r j)=1 :=
    Finset.prod_eq_one (fun j hj => hr.2 j (Finset.mem_erase.mp hj).1)
  rw [H] at he
  omega

#print axioms Law.good_singletons
#print axioms Law.sign_of_covered
end Zaremsky.QuarterArray
