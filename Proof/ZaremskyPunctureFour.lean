import ZaremskyProjectionRanks

namespace Zaremsky.PunctureFour
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.QuadraticWeight

variable {I : Type*} [Fintype I]

/-- Puncturing a single coordinate of a distance-four binary code and
packing radius-one balls gives the inequalities needed at lengths 4–6. -/
theorem packing (N : Submodule Bit (I→Bit))
    (hMin : ∀ f : N,f≠0 → 4≤weight f.val)
    (i : I) : Fintype.card I * 2^(Module.finrank Bit N) ≤ 2^(Fintype.card I-1) := by
  classical
  let J := {j : I // j≠i}
  letI : Fintype N := Fintype.ofFinite _
  let error (e : Option J) (j : J) : Bit := if e=some j then 1 else 0
  let pack (p : N×Option J) : J→Bit := fun j=>p.1.val j.val+error p.2 j
  have hb (e : Option J) : (Finset.univ.filter (fun j : J=> e=some j)).card≤1 := by
    cases e with
    | none => simp
    | some k =>
      have h : (Finset.univ.filter (fun j : J=>some k=some j))={k} := by ext; simp [eq_comm]
      rw [h,Finset.card_singleton]
  have hInj : Function.Injective pack := by
    rintro ⟨f,e⟩ ⟨g,d⟩ h
    let E := (Finset.univ.filter (fun j : J=> e=some j)).image Subtype.val
    let D := (Finset.univ.filter (fun j : J=> d=some j)).image Subtype.val
    let S := insert i (E∪D)
    have hS : S.card≤3 := by
      have hE := (Finset.card_image_le (f:=Subtype.val)
        (s:=Finset.univ.filter (fun j : J=>e=some j))).trans (hb e)
      have hD := (Finset.card_image_le (f:=Subtype.val)
        (s:=Finset.univ.filter (fun j : J=>d=some j))).trans (hb d)
      have hED := Finset.card_union_le E D
      have hIns := Finset.card_insert_le i (E∪D)
      change E.card≤1 at hE
      change D.card≤1 at hD
      change S.card≤_ at hIns
      omega
    have hsub : (Finset.univ.filter (fun j : I => (f+g).val j=1))⊆S := by
      intro j hj
      by_contra hn
      have hi : j≠i := fun h => hn (h ▸ Finset.mem_insert_self i _)
      let a : J := ⟨j,hi⟩
      have hE : e≠some a := by
        intro h
        exact hn (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)))
      have hD : d≠some a := by
        intro h
        exact hn (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)))
      have H := congrFun h a
      change f.val j+error e a=g.val j+error d a at H
      simp only [error,hE,hD,if_false,add_zero] at H
      have hh : f.val j+g.val j=1 := (Finset.mem_filter.mp hj).2
      rw [H,binary_add_self] at hh
      exact zero_ne_one hh
    have hfg : f+g=0 := by
      by_contra hn
      have hl := hMin _ hn
      have hh := Finset.card_le_card hsub
      change weight (f+g).val≤S.card at hh
      omega
    have hfg' : f=g := by rw [←zero_add g,←hfg,add_assoc,binary_add_self,add_zero]
    subst g
    have hED (j : J) : error e j=error d j := add_left_cancel (congrFun h j)
    have hed : e=d := by
      cases e with
      | none =>
        cases d with
        | none => rfl
        | some j => have hz := hED j; simp [error] at hz
      | some j =>
        have hz := hED j
        by_cases h : d=some j
        · exact h.symm
        · simp [error,h] at hz
    rw [hed]
  have h := Fintype.card_le_of_injective pack hInj
  have hc : Fintype.card J=Fintype.card I-1 := by
    change Fintype.card {j : I // ¬j=i} = _
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
  have hJ : Fintype.card (J→Bit)=2^(Fintype.card J) := by simp [Fintype.card_pi,ZMod.card]
  rw [Fintype.card_prod,Fintype.card_option,hJ,hc,
    Module.card_eq_pow_finrank (K:=Bit) (V:=N),ZMod.card] at h
  have hp := Fintype.card_pos_iff.mpr ⟨i⟩
  rw [show Fintype.card I-1+1=Fintype.card I by omega,mul_comm] at h
  exact h

/-- The exact small-length refinement of the self-orthogonal bound:
dimension one requires four coordinates, dimension two at least six,
and dimension at least three needs four extra coordinates. -/
theorem length_bounds (N : Submodule Bit (I→Bit))
    (hMin : ∀ f : N,f≠0 → 4≤weight f.val)
    (hSelf : 2*Module.finrank Bit N≤Fintype.card I) :
    let v := Module.finrank Bit N
    let j := Fintype.card I
    (1≤v → 4≤j) ∧ (2≤v → 6≤j) ∧ (3≤v → v+4≤j) := by
  classical
  let v := Module.finrank Bit N
  let j := Fintype.card I
  change (1≤v → 4≤j) ∧ (2≤v → 6≤j) ∧ (3≤v → v+4≤j)
  change 2*v≤j at hSelf
  have h4 (h : 1≤v) : 4≤j := by
    have hF : ∃ f : N,f≠0 := by
      by_contra! hall
      have hb : N=⊥ := (Submodule.eq_bot_iff N).mpr (fun f hf=>congrArg Subtype.val (hall ⟨f,hf⟩))
      have hv : v=0 := by dsimp [v]; rw [hb,finrank_bot]
      omega
    obtain ⟨f,hf⟩ := hF
    exact (hMin f hf).trans (Finset.card_le_univ _)
  have hp (h : 1≤v) : j*2^v≤2^(j-1) := by
    have h4 := h4 h
    let i := (Fintype.card_pos_iff.mp (show 0<Fintype.card I by omega) : Nonempty I).some
    exact packing N hMin i
  have h6 (h : 2≤v) : 6≤j := by
    by_cases hn : 6≤j
    · exact hn
    exfalso
    have hlo := h4 (show 1≤v by omega)
    have he : j=4 ∨ j=5 := by omega
    have hf := hp (by omega)
    have hh := Nat.mul_le_mul_left j (Nat.pow_le_pow_right (by decide : 0<2) h)
    change j*(2:Nat)^2≤j*2^v at hh
    have hf' := hh.trans hf
    rcases he with he|he <;> rw [he] at hf' <;> norm_num at hf'
  refine ⟨h4,h6,?_⟩
  intro h
  by_cases hv : 4≤v
  · omega
  have he : v=3 := by omega
  by_cases hn : v+4≤j
  · exact hn
  exfalso
  have hlo := h6 (show 2≤v by omega)
  have hj : j=6 := by omega
  have hP := hp (by omega)
  rw [he,hj] at hP
  norm_num at hP

#print axioms packing
#print axioms length_bounds
end Zaremsky.PunctureFour
