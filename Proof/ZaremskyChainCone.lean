import ZaremskyFiniteSupportChains

namespace Zaremsky.Simplicial.FiniteSupport

variable {V : Type} {K : Complex V}

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T

def Supported (s : Finset V) (x : Chain K n) : Prop :=
  ∀ a, x a ≠ 0 → a.val ⊆ s

theorem supported_mono {s t : Finset V} {x : Chain K n} (hx : Supported s x) (hst : s ⊆ t) :
    Supported t x := fun a ha => (hx a ha).trans hst

theorem supported_zero (s : Finset V) : Supported s (0 : Chain K n) :=
  fun _ ha => False.elim (ha rfl)

theorem supported_add {s : Finset V} {x y : Chain K n} (hx : Supported s x) (hy : Supported s y) :
    Supported s (x+y) := by
  intro a ha
  by_cases h : x a = 0
  · apply hy a
    simpa [h] using ha
  · exact hx a h

theorem supported_single (a : K.Face n) (c : Bit) {s : Finset V} (h : a.val ⊆ s) :
    Supported s (Finsupp.single a c) := by
  intro b hb
  by_cases he : a=b
  · simpa [← he] using h
  · simp [he] at hb

theorem supported_sum {I : Type} (u : Finset I) (f : I → Chain K n) (s : Finset V)
    (hf : ∀ i ∈ u, Supported s (f i)) : Supported s (∑ i ∈ u, f i) := by
  induction u using Finset.induction_on with
  | empty => simpa using supported_zero s (K:=K) (n:=n)
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact supported_add (hf a (by simp)) (ih (fun i hi => hf i (by simp [hi])))

def coneBase (v : V) (a : K.Face n) : Chain K (n+1) := by
  classical
  exact
  if h : v ∉ a.val ∧ K.face (insert v a.val) then
    basis ⟨insert v a.val,h.2,by rw [Finset.card_insert_of_notMem h.1,a.property.2]⟩
  else 0

def cone (v : V) (n : Nat) : Chain K n →+ Chain K (n+1) :=
  extend (coneBase v)

theorem cone_single (v : V) (a : K.Face n) (c : Bit) (b : K.Face (n+1)) :
    cone v n (Finsupp.single a c) b = if v ∉ a.val ∧ insert v a.val = b.val then c else 0 := by
  rw [cone,extend_single]
  unfold coneBase
  split
  · rename_i h
    have he : (⟨insert v a.val,h.2,by rw [Finset.card_insert_of_notMem h.1,a.property.2]⟩ :
        K.Face (n+1)) = b ↔ insert v a.val = b.val :=
      ⟨congrArg Subtype.val,fun H => Subtype.ext H⟩
    simp [basis,Finsupp.single_apply,he,h.1]
  · rename_i h
    rw [smul_zero,Finsupp.zero_apply,ite_eq_right]
    exact fun H => h ⟨H.1,H.2.symm ▸ b.property.1⟩

theorem cone_coeff (v : V) (x : Chain K n) (b : K.Face (n+1)) :
    cone v n x b = if h : v ∈ b.val then x (erase b ⟨v,h⟩) else 0 := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add,Finsupp.add_apply,hx,hy]
    split <;> simp
  | single a c =>
    rw [cone_single]
    by_cases h : v ∈ b.val
    · rw [dite_eq_left h]
      have he : insert v a.val = b.val ↔ a = erase b ⟨v,h⟩ := by
        constructor
        · intro H
          by_cases hm : v ∈ a.val
          · have hh := congrArg Finset.card H
            rw [Finset.insert_eq_of_mem hm,a.property.2,b.property.2] at hh
            omega
          · apply Subtype.ext
            change a.val=b.val.erase v
            rw [← H,Finset.erase_insert hm]
        · intro H
          rw [H]
          exact Finset.insert_erase h
      by_cases H : a = erase b ⟨v,h⟩
      · have hv : v ∉ a.val := by rw [H]; change v ∉ b.val.erase v; simp
        rw [ite_eq_left ⟨hv,he.mpr H⟩, Finsupp.single_apply, ite_eq_left H]
      · simp [he,H]
    · rw [dite_eq_right h]
      rw [ite_eq_right]
      exact fun H => h (H.2 ▸ Finset.mem_insert_self _ _)

theorem cone_supported (v : V) {s : Finset V} (hv : v ∈ s) {x : Chain K n}
    (hx : Supported s x) : Supported s (cone v n x) := by
  intro b hb
  rw [cone_coeff] at hb
  by_cases h : v ∈ b.val
  · rw [dite_eq_left h] at hb
    have H := hx _ hb
    change b.val.erase v ⊆ s at H
    rw [← Finset.insert_erase h]
    exact Finset.insert_subset hv H
  · simp [h] at hb

theorem cone_empty (s : Finset V) (hs : K.face s) (v : V) (hv : v ∈ s) (x : Chain K 0) :
    d K 0 (cone v 0 x) = x := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single a c =>
    have ha : a.val = ∅ := Finset.card_eq_zero.mp a.property.2
    have hn : v ∉ a.val := by simp [ha]
    have hf : K.face (insert v a.val) := K.down hs (Finset.insert_subset hv (by simp [ha]))
    rw [cone,extend_single]
    unfold coneBase
    rw [dite_eq_left ⟨hn,hf⟩]
    simp only [basis,Finsupp.smul_single,smul_eq_mul,mul_one]
    ext b
    have hb : b.val = ∅ := Finset.card_eq_zero.mp b.property.2
    have H : a = b := Subtype.ext (ha.trans hb.symm)
    rw [d_coeff,Finsupp.single_apply,ite_eq_left H,ite_eq_left (by simp [hb])]

private theorem cone_identity_single (s : Finset V) (v : V)
    (hs : ∀ u, K.face u → u ⊆ s → K.face (insert v u))
    (a : K.Face (n+1)) (c : Bit) (ha : a.val ⊆ s) :
    d K (n+1) (cone v (n+1) (Finsupp.single a c)) +
      cone v n (d K n (Finsupp.single a c)) = Finsupp.single a c := by
  classical
  ext b
  simp only [Finsupp.add_apply,cone_coeff,d_coeff,Finsupp.single_apply]
  rw [cone,extend_single]
  unfold coneBase
  have hsame : a.val = b.val ↔ a = b := ⟨fun H => Subtype.ext H,congrArg Subtype.val⟩
  by_cases hva : v ∈ a.val
  · rw [dite_eq_right (fun H => H.1 hva),smul_zero,map_zero,Finsupp.zero_apply,zero_add]
    by_cases hvb : v ∈ b.val
    · rw [dite_eq_left hvb]
      have hsub : (erase b ⟨v,hvb⟩).val ⊆ a.val ↔ a=b := by
        change b.val.erase v ⊆ a.val ↔ a=b
        constructor
        · intro H
          have hh := Finset.insert_subset hva H
          rw [Finset.insert_erase hvb] at hh
          exact hsame.mp ((Finset.eq_of_subset_of_card_le hh (by rw [a.property.2,b.property.2])).symm)
        · intro H
          rw [H]
          exact Finset.erase_subset _ _
      simp only [hsub]
    · have hn : a ≠ b := fun H => hvb (H ▸ hva)
      rw [dite_eq_right hvb,ite_eq_right hn]
  · have hf := hs a.val a.property.1 ha
    rw [dite_eq_left ⟨hva,hf⟩]
    simp only [basis,Finsupp.smul_single,smul_eq_mul,mul_one,d_coeff]
    by_cases hvb : v ∈ b.val
    · have hn : a ≠ b := fun H => hva (H.symm ▸ hvb)
      rw [dite_eq_left hvb,ite_eq_right hn]
      have hsub : b.val ⊆ insert v a.val ↔ (erase b ⟨v,hvb⟩).val ⊆ a.val := by
        change b.val ⊆ insert v a.val ↔ b.val.erase v ⊆ a.val
        constructor
        · intro H u hu
          exact (Finset.mem_insert.mp (H (Finset.mem_erase.mp hu).2)).resolve_left
            (Finset.mem_erase.mp hu).1
        · intro H u hu
          by_cases h : u=v
          · simp [h]
          · exact Finset.mem_insert_of_mem (H (Finset.mem_erase.mpr ⟨h,hu⟩))
      change (if b.val ⊆ insert v a.val then c else 0) +
        (if (erase b ⟨v,hvb⟩).val ⊆ a.val then c else 0) = 0
      simp only [hsub]
      split
      · rw [← two_mul,show (2:Bit)=0 by decide,zero_mul]
      · exact zero_add 0
    · rw [dite_eq_right hvb,add_zero]
      have hsub : b.val ⊆ insert v a.val ↔ a=b := by
        constructor
        · intro H
          have hb : b.val ⊆ a.val := fun u hu =>
            (Finset.mem_insert.mp (H hu)).resolve_left (fun h => hvb (h ▸ hu))
          exact hsame.mp ((Finset.eq_of_subset_of_card_le hb (by rw [a.property.2,b.property.2])).symm)
        · intro H
          rw [H]
          exact Finset.subset_insert _ _
      change (if b.val ⊆ insert v a.val then c else 0) = (if a=b then c else 0)
      simp only [hsub]

/-- Coning to a vertex of a containing simplex gives the reduced chain contraction. -/
theorem cone_identity (s : Finset V) (v : V)
    (hs : ∀ u, K.face u → u ⊆ s → K.face (insert v u))
    (x : Chain K (n+1)) (hx : Supported s x) :
    d K (n+1) (cone v (n+1) x) + cone v n (d K n x) = x := by
  classical
  let P : Chain K (n+1) →+ Chain K (n+1) :=
    (d K (n+1)).comp (cone v (n+1)) + (cone v n).comp (d K n)
  change P x = x
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  exact cone_identity_single s v hs a (x a) (hx a (Finsupp.mem_support_iff.mp ha))

theorem fill_conical (s : Finset V) (v : V) (hv : v ∈ s)
    (hs : ∀ u, K.face u → u ⊆ s → K.face (insert v u))
    (x : Chain K n) (hx : Supported s x) (hc : Cycle x) :
    ∃ y : Chain K (n+1), Supported s y ∧ d K n y = x := by
  refine ⟨cone v n x,cone_supported v hv hx,?_⟩
  cases n with
  | zero => exact cone_empty (insert v ∅) (hs ∅ K.empty (Finset.empty_subset _)) v (by simp) x
  | succ n =>
    have h := cone_identity s v hs x hx
    change d K n x = 0 at hc
    simpa [hc] using h

theorem fill_supported (s : Finset V) (hs : K.face s) (v : V) (hv : v ∈ s)
    (x : Chain K n) (hx : Supported s x) (hc : Cycle x) :
    ∃ y : Chain K (n+1), Supported s y ∧ d K n y = x :=
  fill_conical s v hv (fun _ _ hu => K.down hs (Finset.insert_subset hv hu)) x hx hc

#print axioms fill_conical

end
end Zaremsky.Simplicial.FiniteSupport
