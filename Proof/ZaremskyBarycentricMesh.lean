import ZaremskyRealization

namespace Zaremsky.Simplicial.FiniteSupport

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T
local instance (priority := low) (T : Type) [Finite T] : Fintype T := Fintype.ofFinite T

def position (S : FiniteComplex) : (k : Nat) → (S.iter k).V → S.V → ℝ
  | 0 => fun (u : S.V) v => if v=u then 1 else 0
  | k+1 => fun (u : NonemptyFace (S.iter k).K) => barycenter u.val (position S k)

def baseUnion (S : FiniteComplex) : (k : Nat) → Finset (S.iter k).V → Finset S.V
  | 0 => id
  | k+1 => fun s => baseUnion S k (flagUnion (S.iter k).K s)

theorem baseUnion_face (S : FiniteComplex) (k : Nat) (s : Finset (S.iter k).V)
    (hs : (S.iter k).K.face s) : S.K.face (baseUnion S k s) := by
  induction k with
  | zero => exact hs
  | succ k ih => exact ih _ (flagUnion_face _ _ hs)

theorem position_mem (S : FiniteComplex) (k : Nat) (s : Finset (S.iter k).V)
    (hs : (S.iter k).K.face s) (u : (S.iter k).V) (hu : u ∈ s) :
    position S k u ∈ simplex (baseUnion S k s) := by
  induction k with
  | zero =>
    exact vertex_mem S.K u (S.K.down hs (Finset.singleton_subset_iff.mpr hu)) hu
  | succ k ih =>
    change barycenter u.val (position S k) ∈ simplex (baseUnion S k (flagUnion (S.iter k).K s))
    apply barycenter_mem _ u.property.2
    intro w hw
    exact ih _ (flagUnion_face _ _ hs) w ((mem_flagUnion _).mpr ⟨u,hu,hw⟩)

def positionPoint (S : FiniteComplex) (k : Nat) (u : (S.iter k).V)
    (hu : (S.iter k).K.face {u}) : Realization S.K :=
  ⟨position S k u, Set.mem_iUnion.mpr ⟨⟨_,baseUnion_face S k {u} hu⟩,
      position_mem S k {u} hu u (Finset.mem_singleton_self _)⟩⟩

theorem iterCollapse_positive (S : FiniteComplex) (k : Nat) (u : (S.iter k).V)
    (hu : (S.iter k).K.face {u}) :
    0 < position S k u ((iterCollapse S k).toFun u) := by
  induction k with
  | zero =>
    change (0:ℝ) < (if u=u then 1 else 0)
    simp
  | succ k ih =>
    have hn := u.property.2
    have face := u.property.1
    let w := (collapseMap (S.iter k).K).toFun u
    have hw : w ∈ u.val := hn.choose_spec
    change 0 < barycenter u.val (position S k) ((iterCollapse S k).toFun w)
    exact barycenter_positive u.val _ (baseUnion S k u.val) (position_mem _ _ _ face) hw
      (ih w ((S.iter k).K.down face (Finset.singleton_subset_iff.mpr hw)))

def vertexCount (S : FiniteComplex) : Nat := Fintype.card S.V

theorem face_card_le (S : FiniteComplex) (k : Nat) (s : Finset (S.iter k).V)
    (hs : (S.iter k).K.face s) : s.card ≤ vertexCount S := by
  induction k with
  | zero => exact Finset.card_le_univ s
  | succ k ih =>
    letI : DecidableEq (NonemptyFace (S.iter k).K) := Classical.decEq _
    let f : NonemptyFace (S.iter k).K → Nat := fun a => a.val.card - 1
    have hI : s.card = (s.image f).card := by
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb he
      change a.val.card - 1 = b.val.card - 1 at he
      have ha' := Finset.card_pos.mpr a.property.2
      have hb' := Finset.card_pos.mpr b.property.2
      have hE : a.val.card = b.val.card := by omega
      apply Subtype.ext
      rcases hs a ha b hb with hh | hh
      · exact Finset.eq_of_subset_of_card_le hh hE.ge
      · exact (Finset.eq_of_subset_of_card_le hh hE.le).symm
    rw [hI,← Finset.card_range (vertexCount S)]
    apply Finset.card_le_card
    intro m hm
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
    have h := ih u.val u.property.1
    have hu := Finset.card_pos.mpr u.property.2
    apply Finset.mem_range.mpr
    change u.val.card - 1 < vertexCount S
    omega

private theorem average_bound {I : Type} (s : Finset I) (x : I → ℝ) (M : ℝ)
    (h : ∀ i ∈ s, |x i| ≤ M) :
    |∑ i ∈ s, x i| ≤ (s.card : ℝ) * M := by
  calc
    _ ≤ ∑ i ∈ s, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ s, M := Finset.sum_le_sum h
    _ = _ := by simp

private theorem av_dist {I : Type} (s : Finset I) (hs : s.Nonempty)
    (x : I → ℝ) (y δ : ℝ) (h : ∀ i ∈ s, |x i-y| ≤ δ) :
    |(∑ i ∈ s, x i) / (s.card : ℝ) - y| ≤ δ := by
  have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hh : (∑ i ∈ s, (x i-y)) / (s.card : ℝ) = (∑ i ∈ s, x i) / (s.card : ℝ) - y := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    field_simp
  rw [← hh,abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm]
  exact average_bound s _ δ h

theorem nested_barycenters {I : Type} (a b : Finset I) (hab : a ⊆ b) (ha : a.Nonempty)
    (x : I → ℝ) (δ : ℝ) (hx : ∀ u ∈ b, ∀ v ∈ b, |x u-x v| ≤ δ) :
    |(∑ i ∈ a, x i) / (a.card : ℝ) - (∑ i ∈ b, x i) / (b.card : ℝ)| ≤
      ((b.card : ℝ) - a.card) / b.card * δ := by
  have hap : (0:ℝ) < a.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
  have hbp : (0:ℝ) < b.card := Nat.cast_pos.mpr (Finset.card_pos.mpr (ha.mono hab))
  let μ := (∑ i ∈ a, x i) / (a.card : ℝ)
  have hb (v : I) (hv : v ∈ b) : |μ - x v| ≤ δ :=
    av_dist a ha x _ δ (fun u hu => hx u (hab hu) v hv)
  have hS : ∑ i ∈ b, (μ - x i) = ∑ i ∈ b \ a, (μ - x i) := by
    rw [← Finset.sum_sdiff hab (f := fun i => μ-x i)]
    have he : ∑ i ∈ a, (μ - x i) = 0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      dsimp [μ]
      field_simp; ring
    rw [he,add_zero]
  have he : μ - (∑ i ∈ b, x i) / (b.card : ℝ) =
      (∑ i ∈ b, (μ-x i)) / (b.card : ℝ) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    field_simp
  change |μ - (∑ i ∈ b, x i) / (b.card : ℝ)| ≤ _
  rw [he,hS,abs_div,abs_of_pos hbp]
  calc
    _ ≤ (↑(b \ a).card * δ) / (b.card : ℝ) := by
      exact div_le_div_of_nonneg_right (average_bound _ _ δ
        (fun u hu => hb u (Finset.mem_sdiff.mp hu).1)) hbp.le
    _ = _ := by rw [Finset.card_sdiff_of_subset hab,Nat.cast_sub (Finset.card_le_card hab),mul_div_right_comm]

def meshFactor (S : FiniteComplex) : ℝ := (vertexCount S : ℝ) / (vertexCount S + 1 : ℝ)

theorem meshFactor_nonneg (S : FiniteComplex) : 0 ≤ meshFactor S := by unfold meshFactor; positivity

theorem meshFactor_lt_one (S : FiniteComplex) : meshFactor S < 1 := by
  unfold meshFactor
  rw [div_lt_iff₀ (by positivity)]
  linarith

private theorem ratio_le_mesh (S : FiniteComplex) {a b : Nat} (ha : 0 < a)
    (hab : a ≤ b) (hb : b ≤ vertexCount S) :
    ((b : ℝ)-a)/b ≤ meshFactor S := by
  have hbp : (0:ℝ) < b := Nat.cast_pos.mpr (ha.trans_le hab)
  have hm : (0:ℝ) ≤ vertexCount S := Nat.cast_nonneg _
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ vertexCount S := by exact_mod_cast hb
  unfold meshFactor
  rw [div_le_div_iff₀ hbp (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right ha' (show (0:ℝ) ≤ vertexCount S + 1 by positivity)]

theorem position_mesh (S : FiniteComplex) (k : Nat) (s : Finset (S.iter k).V)
    (hs : (S.iter k).K.face s) (u : (S.iter k).V) (hu : u ∈ s)
    (v : (S.iter k).V) (hv : v ∈ s) (j : S.V) :
    |position S k u j - position S k v j| ≤ meshFactor S ^ k := by
  induction k with
  | zero =>
    simp only [position]
    rw [pow_zero]
    split <;> split <;> norm_num
  | succ k ih =>
    let δ := meshFactor S ^ k
    have hn : 0 ≤ δ := pow_nonneg (meshFactor_nonneg S) _
    have H (a b : NonemptyFace (S.iter k).K) (hab : a.val ⊆ b.val) :
        |position S (k+1) a j - position S (k+1) b j| ≤ meshFactor S * δ := by
      change |(∑ i ∈ a.val, position S k i j) / (a.val.card : ℝ) -
        (∑ i ∈ b.val, position S k i j) / (b.val.card : ℝ)| ≤ _
      exact (nested_barycenters a.val b.val hab a.property.2 _ δ
        (fun i hi l hl => ih b.val b.property.1 i hi l hl)).trans
          (mul_le_mul_of_nonneg_right (ratio_le_mesh S (Finset.card_pos.mpr a.property.2)
            (Finset.card_le_card hab) (face_card_le S k b.val b.property.1)) hn)
    rw [pow_succ']
    rcases hs u hu v hv with hh | hh
    · exact H u v hh
    · rw [abs_sub_comm]
      exact H v u hh

#print axioms position_mesh
end
end Zaremsky.Simplicial.FiniteSupport
