import ZaremskyFlatTypeRange

namespace Zaremsky.FlatCoordinates
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.CubicCoordinates
open Zaremsky.VolumeForms
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

private theorem bit_cases (x : Bit) : x=0 ∨ x=1 :=
  (by decide : ∀ x : Bit,x=0 ∨ x=1) x

variable {G : Type*} [AddCommGroup G] [Module Bit G] [Fintype G]

private theorem finrank_four (hG : Fintype.card G=16) :
    Module.finrank Bit G=4 := by
  have H := Module.card_eq_pow_finrank (K:=Bit) (V:=G)
  rw [hG,ZMod.card] at H
  exact (Nat.pow_right_injective (by decide : 1<(2:Nat))) H.symm

private theorem coordinates {S : Set G} (hG : Fintype.card G=16)
    (h : LinearIndepOn Bit id S) :
    ∃ E : G≃ₗ[Bit] Cube 4, ∀ x∈S,∃ j : Fin 4,E x=Pi.single j 1 := by
  classical
  let I := h.extend (Set.subset_univ _)
  letI : Fintype I := Fintype.ofFinite _
  let B := Module.Basis.extend h
  have hc : Fintype.card I=4 := by
    rw [←Module.finrank_eq_card_basis B,finrank_four hG]
  let e := Fintype.equivFinOfCardEq hc
  let E := B.repr.trans (Finsupp.domLCongr (R:=Bit) e) |>.trans (Finsupp.linearEquivFunOnFinite Bit Bit (Fin 4))
  refine ⟨E,?_⟩
  intro x hx
  let i : I := ⟨x,Module.Basis.subset_extend h hx⟩
  refine ⟨e i,?_⟩
  have hi : B i=x := Module.Basis.extend_apply_self h i
  rw [←hi]
  change Finsupp.linearEquivFunOnFinite Bit Bit (Fin 4)
        (Finsupp.domLCongr (R:=Bit) e (B.repr (B i)))=_
  rw [Module.Basis.repr_self,Finsupp.domLCongr_single,Finsupp.linearEquivFunOnFinite_single]

omit [Fintype G] in
private theorem independent_pair {a b : G} (ha : a≠0) (hb : b≠0) (hab : a≠b) :
    LinearIndepOn Bit id ({a,b}:Set G) :=
  linearIndepOn_id_pair (K:=Bit) ha (fun c=>by
    rcases bit_cases c with rfl|rfl
    · simpa only [zero_smul] using Ne.symm hb
    · simpa only [one_smul] using hab)

omit [Fintype G] in
private theorem independent_triple {a b c : G} (ha : a≠0) (hb : b≠0)
    (hc : c≠0) (hab : a≠b) (hca : c≠a) (hcb : c≠b) (h : c≠a+b) :
    LinearIndepOn Bit id (insert c ({a,b}:Set G)) := by
  rw [linearIndepOn_id_insert (by simp [hca,hcb])]
  refine ⟨independent_pair ha hb hab,?_⟩
  intro he
  obtain ⟨s,t,he⟩ := Submodule.mem_span_pair.mp he
  rcases bit_cases s with rfl|rfl <;> rcases bit_cases t with rfl|rfl
  · exact hc (by simpa using he.symm)
  · exact hcb (by simpa using he.symm)
  · exact hca (by simpa using he.symm)
  · exact h (by simpa using he.symm)

def unit (i : Fin 4) : Cube 4 := Pi.single i 1


/-- A permutation sends three distinct coordinate directions to the first
three, with the two-direction version obtained by choosing a third one. -/
private theorem perm_three (i j k : Fin 4) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∃ p : Equiv.Perm (Fin 4),p i=0 ∧ p j=1 ∧ p k=2 := by
  let p := Equiv.swap i 0
  have hi : p i=0 := Equiv.swap_apply_left _ _
  let q := Equiv.swap (p j) 1
  have hj : q (p j)=1 := Equiv.swap_apply_left _ _
  have hq : q 0=0 := Equiv.swap_apply_of_ne_of_ne (fun e=>hij (p.injective (hi.trans e))) (by decide)
  let r := Equiv.swap (q (p k)) 2
  have h0 : r 0=0 := Equiv.swap_apply_of_ne_of_ne
    (fun e=>hik ((p.trans q).injective ((congrArg q hi).trans (hq.trans e)))) (by decide)
  have h1 : r 1=1 := Equiv.swap_apply_of_ne_of_ne
    (fun e=>hjk ((p.trans q).injective (hj.trans e))) (by decide)
  refine ⟨p.trans q |>.trans r,?_ ,?_ ,?_⟩
  · change r (q (p i))=0; rw [hi,hq,h0]
  · change r (q (p j))=1; rw [hj,h1]
  · exact Equiv.swap_apply_left _ _

private def reindex (p : Equiv.Perm (Fin 4)) : Cube 4≃+Cube 4 where
  toFun f := f ∘ p.symm
  invFun f := f ∘ p
  left_inv f := by ext i; simp [Function.comp_def]
  right_inv f := by ext i; simp [Function.comp_def]
  map_add' _ _ := rfl

private theorem reindex_unit (p : Equiv.Perm (Fin 4)) (i : Fin 4) :
    reindex p (unit i)=unit (p i) := by
  ext j
  change unit i (p.symm j)=unit (p i) j
  simp only [unit,Pi.single_apply]
  by_cases h : j=p i
  · simp [h]
  · have h' : p.symm j≠i := fun e=>h (by rw [←e, p.apply_symm_apply])
    simp [h,h',Ne.symm h,Ne.symm h']

theorem normal_two (hG : Fintype.card G=16) {a b : G} (ha : a≠0) (hb : b≠0)
    (hab : a≠b) : ∃ E : G≃+Cube 4,E a=unit 0 ∧ E b=unit 1 := by
  obtain ⟨E,hE⟩ := coordinates hG (independent_pair ha hb hab)
  obtain ⟨i,hi⟩ := hE a (by simp)
  obtain ⟨j,hj⟩ := hE b (by simp)
  have hij : i≠j := fun e=>hab (E.injective (hi.trans (e ▸ hj.symm)))
  have hExtra : ∀ i j : Fin 4,∃ k : Fin 4,i≠k ∧ j≠k := by decide
  obtain ⟨k,hik,hjk⟩ := hExtra i j
  obtain ⟨p,h0,h1,_⟩ := perm_three i j k hij hik hjk
  refine ⟨E.toAddEquiv.trans (reindex p),?_ ,?_⟩
  · change reindex p (E a)=unit 0
    change E a=unit i at hi; rw [hi,reindex_unit,h0]
  · change reindex p (E b)=unit 1
    change E b=unit j at hj; rw [hj,reindex_unit,h1]

theorem normal_three (hG : Fintype.card G=16) {a b c : G} (ha : a≠0) (hb : b≠0) (hc : c≠0)
    (hab : a≠b) (hca : c≠a) (hcb : c≠b) (h : c≠a+b) :
    ∃ E : G≃+Cube 4,E a=unit 0 ∧ E b=unit 1 ∧ E c=unit 2 := by
  obtain ⟨E,hE⟩ := coordinates hG (independent_triple ha hb hc hab hca hcb h)
  obtain ⟨i,hi⟩ := hE a (by simp)
  obtain ⟨j,hj⟩ := hE b (by simp)
  obtain ⟨k,hk⟩ := hE c (by simp)
  have hij : i≠j := fun e=>hab (E.injective (hi.trans (e ▸ hj.symm)))
  have hik : i≠k := fun e=>hca (E.injective (hk.trans (e ▸ hi.symm)))
  have hjk : j≠k := fun e=>hcb (E.injective (hk.trans (e ▸ hj.symm)))
  obtain ⟨p,h0,h1,h2⟩ := perm_three i j k hij hik hjk
  refine ⟨E.toAddEquiv.trans (reindex p),?_ ,?_ ,?_⟩
  · change reindex p (E a)=unit 0
    change E a=unit i at hi; rw [hi,reindex_unit,h0]
  · change reindex p (E b)=unit 1
    change E b=unit j at hj; rw [hj,reindex_unit,h1]
  · change reindex p (E c)=unit 2
    change E c=unit k at hk; rw [hk,reindex_unit,h2]

#print axioms normal_two
#print axioms normal_three
end Zaremsky.FlatCoordinates
