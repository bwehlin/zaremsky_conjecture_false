import ZaremskyRecoveryBlocks
import Mathlib.Data.ZMod.Basic

namespace Zaremsky.TypeRecovery
open scoped BigOperators
open Zaremsky.RecoveryRank Zaremsky.RecoveryBlocks

variable {I G : Type*} [Fintype I] [AddCommGroup G]

private noncomputable def key (v : I → G) (g : G) : Nat := by
  classical
  exact if h : ∃ i, v i = g then ((Fintype.equivFin I) (Classical.choose h)).val else 0

omit [AddCommGroup G] in
private theorem key_inj (v : I → G) {g h : G} (hg : ∃ i, v i = g)
    (hh : ∃ i, v i = h) (he : key v g = key v h) : g = h := by
  classical
  unfold key at he
  rw [dif_pos hg, dif_pos hh] at he
  have he' := (Fintype.equivFin I).injective (Fin.ext he)
  exact (Classical.choose_spec hg).symm.trans ((congrArg v he').trans (Classical.choose_spec hh))

/-- One representative for each unordered pair of occupied types separated
by the specified nonzero two-torsion type. -/
noncomputable def reps [DecidableEq G] (v : I → G) (d : G) : Finset G :=
  (Finset.univ.image v).filter (fun a => a+d ∈ Finset.univ.image v ∧ key v a < key v (a+d))

variable [DecidableEq G]

private theorem rep_mem (v : I → G) (d a : G) :
    a ∈ reps v d ↔ (∃ i, v i = a) ∧ (∃ i, v i = a+d) ∧ key v a < key v (a+d) := by
  simp [reps]

omit [DecidableEq G] in
private theorem inverse_shift (d a : G) (hd : d+d=0) : a+d+d=a := by
  rw [add_assoc, hd, add_zero]

private theorem disjoint_ends (v : I → G) (d : G) (hd : d+d=0)
    {a b : G} (ha : a ∈ reps v d) (hb : b ∈ reps v d) : a ≠ b+d := by
  intro he
  have h1 := ((rep_mem _ _ _).mp ha).2.2
  have h2 := ((rep_mem _ _ _).mp hb).2.2
  rw [he, inverse_shift _ _ hd] at h1
  omega

private theorem contains_choice (v : I → G) (d : G) (hd : d+d=0) (hn : d≠0)
    (i j : I) (h : v j = v i+d) :
    v i ∈ reps v d ∨ v j ∈ reps v d := by
  have hne : v i ≠ v j := by
    intro he
    apply hn
    exact add_left_cancel ((h.symm.trans he.symm).trans (add_zero _).symm)
  have hini : key v (v i) ≠ key v (v j) :=
    fun he => hne (key_inj v ⟨i,rfl⟩ ⟨j,rfl⟩ he)
  have hj : v j+d = v i := by rw [h,inverse_shift _ _ hd]
  rcases lt_or_gt_of_ne hini with hlt | hgt
  · left
    apply (rep_mem _ _ _).mpr
    rw [← h]
    exact ⟨⟨i,rfl⟩,⟨j,rfl⟩,hlt⟩
  · right
    apply (rep_mem _ _ _).mpr
    rw [hj]
    exact ⟨⟨j,rfl⟩,⟨i,rfl⟩,hgt⟩

/-- The selected representatives account for exactly half of the
occupied endpoints of the directed difference. -/
theorem reps_double (v : I→G) (d : G) (hd : d+d=0) (hn : d≠0) :
    2*(reps v d).card =
      ((Finset.univ.image v).filter (fun a=>a+d∈Finset.univ.image v)).card := by
  classical
  let S := reps v d
  let T := S.image (fun a=>a+d)
  let U := (Finset.univ.image v).filter (fun a=>a+d∈Finset.univ.image v)
  have ht : T.card=S.card :=
    Finset.card_image_of_injective _ (fun _ _ h=>add_right_cancel h)
  have hd' : Disjoint S T := Finset.disjoint_left.mpr (by
    intro a ha hb
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp hb
    exact disjoint_ends v d hd ha hb he.symm)
  have heq : S∪T=U := by
    ext a
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · obtain ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩ := (rep_mem _ _ _).mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi⟩,
          Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩⟩
      · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨⟨i,hi⟩,⟨j,hj⟩,_⟩ := (rep_mem _ _ _).mp hb
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩,
          Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hi.trans (inverse_shift d b hd).symm⟩⟩
    · intro h
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h₁
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h₂
      have H := contains_choice v d hd hn i j (by rw [hi]; exact hj)
      rw [hi,hj] at H
      rcases H with H|H
      · exact Finset.mem_union_left _ H
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a+d,H,inverse_shift d a hd⟩)
  change 2*S.card=U.card
  rw [←heq,Finset.card_union_of_disjoint hd',ht]
  omega

private noncomputable def leftC (v : I → G) (d : G) (t : I → ℚ)
    (k : ↥(reps v d)) (i : I) : ℚ := if v i = k.val then t i else 0

private noncomputable def rightC (v : I → G) (d : G) (t : I → ℚ)
    (k : ↥(reps v d)) (i : I) : ℚ := if v i = k.val+d then t i else 0

private theorem term_outside (v : I → G) (d : G) (t : I → ℚ)
    (k : ↥(reps v d)) (i j : I)
    (hn : ¬((v i = k.val ∧ v j = k.val+d) ∨ (v j = k.val ∧ v i = k.val+d))) :
    leftC v d t k i * rightC v d t k j + rightC v d t k i * leftC v d t k j = 0 := by
  unfold leftC rightC
  by_cases hi : v i = k.val <;> by_cases hj : v j = k.val <;>
    by_cases hi' : v i = k.val+d <;> by_cases hj' : v j = k.val+d <;>
    simp_all

private theorem edge_expansion (v : I → G) (d : G) (hd : d+d=0) (hn : d≠0)
    (t : I → ℚ) (i j : I) :
    (∑ k : ↥(reps v d),
      (leftC v d t k i * rightC v d t k j + rightC v d t k i * leftC v d t k j)) =
      if v j = v i+d then t i * t j else 0 := by
  classical
  let E (k : ↥(reps v d)) := leftC v d t k i * rightC v d t k j +
    rightC v d t k i * leftC v d t k j
  by_cases h : v j = v i+d
  · rw [if_pos h]
    have hj : v i = v j+d := by rw [h, inverse_shift _ _ hd]
    have hne : v i ≠ v j := by
      intro he
      apply hn
      exact add_left_cancel ((h.symm.trans he.symm).trans (add_zero _).symm)
    rcases contains_choice v d hd hn i j h with hi | hi
    · let k : ↥(reps v d) := ⟨v i,hi⟩
      change (∑ b, E b) = _
      rw [Finset.sum_eq_single k]
      · simp [E,k,leftC,rightC,h, hn,hne, Ne.symm hne]
      · intro b _ hb
        apply term_outside v d
        rintro (⟨ha,_⟩ | ⟨ha,_⟩)
        · exact hb (Subtype.ext ha.symm)
        · exact disjoint_ends v d hd b.property hi (ha.symm.trans h)
      · simp
    · let k : ↥(reps v d) := ⟨v j,hi⟩
      change (∑ b, E b) = _
      rw [Finset.sum_eq_single k]
      · simp [E,k,leftC,rightC,hj,hn,hne,Ne.symm hne]
      · intro b _ hb
        apply term_outside v d
        rintro (⟨ha,_⟩ | ⟨ha,_⟩)
        · exact disjoint_ends v d hd b.property hi (ha.symm.trans hj)
        · exact hb (Subtype.ext ha.symm)
      · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b _
    apply term_outside v d
    rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
    · exact h (by rw [ha,hb])
    · exact h (by rw [ha,hb,inverse_shift _ _ hd])

variable {U : Type*} [Fintype U]

/-- A Gram of recovery types has one block per occupied unordered
type pair. The proof uses signed rational vectors, not eigenvalues. -/
theorem recovery_pair_bounds [DecidableEq I]
    (Y : U → I → ℚ) (w : U → ℚ)
    [Fintype {r : U // 0 < w r}] [Fintype {r : U // w r < 0}]
    (v : I → G) (d : G) (hd : d+d=0) (hn : d≠0)
    (t : I → ℚ) (q : ℚ) (ht : ∀ i, t i ^ 2 = 1) (hq : q^2=1)
    (hGram : ∀ i j, (∑ r, w r * Y r i * Y r j) =
      (if i=j then 4 else 0) + (if v j = v i+d then -8*q*t i*t j else 0)) :
    Fintype.card I ≤ Fintype.card {r : U // 0 < w r} + (reps v d).card ∧
      (reps v d).card ≤ Fintype.card {r : U // w r < 0} := by
  classical
  let B := ↥(reps v d)
  let a (k : B) (i : I) := q * leftC v d t k i
  let b (k : B) (i : I) := rightC v d t k i
  have h (i j : I) : (∑ r, w r * Y r i * Y r j) =
      (if i=j then 4 else 0) + (-8) * ∑ k : B, (a k i * b k j + b k i * a k j) := by
    rw [hGram]
    congr 1
    have he (k : B) : a k i * b k j + b k i * a k j =
        q * (leftC v d t k i * rightC v d t k j + rightC v d t k i * leftC v d t k j) := by
      dsimp [a,b]
      ring
    simp only [he, ← Finset.mul_sum]
    rw [edge_expansion v d hd hn]
    by_cases h : v j = v i + d
    · simp only [h, if_true]; ring
    · simp [h]
  have H := form_of_blocks Y w a b 4 (-8) h
  have H' (x : I → ℚ) : signedForm Y w x =
      (∑ i, 4 * x i ^ 2) + ∑ k, (-16) * shoreSum a x k * shoreSum b x k := by
    rw [H, show (2:ℚ)*(-8) = -16 by ring]
  have cardB : Fintype.card B = (reps v d).card := Fintype.card_coe _
  constructor
  · rw [← cardB]
    exact bipartite_gram_le_positive_plus_blocks Y w (shoreSum a) (shoreSum b) (fun _ => -16)
      4 (by decide) H'
  · rw [← cardB]
    have exL (k : B) : ∃ i, v i = k.val := ((rep_mem _ _ _).mp k.property).1
    have exR (k : B) : ∃ i, v i = k.val+d := ((rep_mem _ _ _).mp k.property).2.1
    let l (k : B) := Classical.choose (exL k)
    let r (k : B) := Classical.choose (exR k)
    have hl (k : B) : v (l k) = k.val := Classical.choose_spec (exL k)
    have hr (k : B) : v (r k) = k.val+d := Classical.choose_spec (exR k)
    have hi : Function.Injective (fun p : B × Bool => if p.2 then r p.1 else l p.1) := by
      rintro ⟨p,x⟩ ⟨k,y⟩ hh
      cases x <;> cases y
      · have he : l p = l k := hh
        rw [Prod.mk.injEq]
        exact ⟨Subtype.ext ((hl p).symm.trans ((congrArg v he).trans (hl k))),rfl⟩
      · have he : l p = r k := hh
        exact False.elim (disjoint_ends v d hd p.property k.property
          ((hl p).symm.trans ((congrArg v he).trans (hr k))))
      · have he : r p = l k := hh
        exact False.elim (disjoint_ends v d hd k.property p.property
          ((hl k).symm.trans ((congrArg v he.symm).trans (hr p))))
      · have he : r p = r k := hh
        rw [Prod.mk.injEq]
        exact ⟨Subtype.ext (add_right_cancel ((hr p).symm.trans ((congrArg v he).trans (hr k)))),rfl⟩
    apply negative_by_witnesses Y w a b H' l r (fun k => q*t (l k)) (fun k => t (r k))
    · intro k
      rw [mul_pow,hq,ht,one_mul]
    · exact fun k => ht _
    · exact hi
    · intro k p
      have he : p.val = k.val ↔ k = p := ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩
      by_cases hk : k = p <;> simp [a,leftC,hl,he,hk]
    · intro k p
      have he : p.val + d ≠ k.val := Ne.symm (disjoint_ends v d hd k.property p.property)
      simp [a,leftC,hr,he]
    · intro k p
      have he : p.val ≠ k.val + d := disjoint_ends v d hd p.property k.property
      simp [b,rightC,hl,he]
    · intro k p
      have he : p.val + d = k.val + d ↔ k = p :=
        ⟨fun h => Subtype.ext (add_right_cancel h).symm, fun h => by rw [h]⟩
      simp [b,rightC,hr,he]

/-- A nonzero binary probe has weight at least six if a distinguished
one-bit position has four recovery pairs and the labels sum to zero. -/
theorem probe_weight_six [DecidableEq I] (v : I → G) (p : G →+ ZMod 2)
    (i : I) (hi : p (v i) = 1) (hd : v i + v i = 0)
    (hzero : (∑ i, v i) = 0)
    (hr : 4 ≤ (reps (fun j : {j : I // j ≠ i} => v j.val) (v i)).card) :
    6 ≤ (Finset.univ.filter (fun j => p (v j) = 1)).card := by
  classical
  let J := {j : I // j ≠ i}
  let u : J → G := fun j => v j.val
  let d := v i
  let S := reps u d
  let B := ↥S
  let W := {j : I // p (v j) = 1}
  have hs (k : B) : ∃ j : J,
      (u j = k.val ∨ u j = k.val + d) ∧ p (u j) = 1 := by
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,_⟩ := (rep_mem _ _ _).mp k.property
    by_cases hh : p k.val = 1
    · exact ⟨a, Or.inl ha, by rwa [ha]⟩
    · refine ⟨b, Or.inr hb, ?_⟩
      have hb' : ∀ z : ZMod 2, z ≠ 1 → z = 0 := by decide
      rw [hb,map_add,hb' _ hh, show p d = 1 from hi,zero_add]
  let j (k : B) := Classical.choose (hs k)
  have hj (k : B) := Classical.choose_spec (hs k)
  have hj' : Function.Injective j := by
    intro a b he
    have hh := congrArg u he
    rcases (hj a).1 with ha | ha <;> rcases (hj b).1 with hb | hb
    · exact Subtype.ext (ha.symm.trans (hh.trans hb))
    · exact False.elim (disjoint_ends u d hd a.property b.property (ha.symm.trans (hh.trans hb)))
    · exact False.elim (disjoint_ends u d hd b.property a.property (hb.symm.trans (hh.symm.trans ha)))
    · exact Subtype.ext (add_right_cancel (ha.symm.trans (hh.trans hb)))
  let incl : Option B → W
    | none => ⟨i,hi⟩
    | some a => ⟨(j a).val, (hj a).2⟩
  have hinj : Function.Injective incl := by
    intro a b hh
    cases a <;> cases b
    · rfl
    · exact False.elim ((j _).property (congrArg Subtype.val hh).symm)
    · exact False.elim ((j _).property (congrArg Subtype.val hh))
    · apply congrArg some
      apply hj'
      apply Subtype.ext
      exact congrArg (fun x : W => x.val) hh
  have hc := Fintype.card_le_of_injective incl hinj
  have hB : Fintype.card B = S.card := Fintype.card_coe _
  have hw : Fintype.card W = (Finset.univ.filter (fun j => p (v j) = 1)).card :=
    Fintype.card_subtype _
  rw [Fintype.card_option, hB, hw] at hc
  change 4 ≤ S.card at hr
  have heven : 2 ∣ (Finset.univ.filter (fun j => p (v j) = 1)).card := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have hh := congrArg p hzero
    rw [map_sum, map_zero] at hh
    have he (j : I) : p (v j) = if p (v j) = 1 then 1 else 0 := by
      have hbit : ∀ z : ZMod 2, z = 1 ∨ z = 0 := by decide
      rcases hbit (p (v j)) with h | h <;> simp [h]
    have hsum : (∑ j, p (v j)) = ∑ j, if p (v j) = 1 then 1 else 0 :=
      Finset.sum_congr rfl (fun j _ => he j)
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    exact hh
  omega

#print axioms recovery_pair_bounds
#print axioms probe_weight_six

end Zaremsky.TypeRecovery
