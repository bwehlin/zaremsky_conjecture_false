import ZaremskyQuarterKernel

namespace Zaremsky.QuarterArray
open scoped BigOperators

def Law.same (L : Law) (i j : Col) : Prop := i=j ∨ 0<L.entry i j

instance (L : Law) (i j : Col) : Decidable (L.same i j) :=
  inferInstanceAs (Decidable (i=j ∨ 0<L.entry i j))

def Law.block (L : Law) (i : Col) : Finset Col := Finset.univ.filter (L.same i)

theorem Law.block_iff (L : Law) (i j : Col) : j∈L.block i ↔ L.same i j := by
  classical
  simp [block]

theorem Law.same_refl (L : Law) (i : Col) : L.same i i := Or.inl rfl

theorem Law.same_symm (L : Law) {i j : Col} (h : L.same i j) : L.same j i := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rwa [L.entry_symm])

theorem Law.entry_swap (L : Law) (hF : L.FifthBound) {i j k : Col}
    (h : L.same i j) (hki : k≠i) (hkj : k≠j) : L.entry i k=L.entry j k := by
  rcases h with h|h
  · subst j; rfl
  by_cases hne : i=j
  · subst j; rfl
  have hs := L.positive_swap hF i j hne (by
    rw [L.entry_pair i j hne] at h
    have hh : (0:ℚ)<(↑(∑ r,L.y r i*L.y r j):ℚ) := by linarith only [h]
    exact_mod_cast hh) k hki hkj
  rw [L.entry_pair i k hki.symm,L.entry_pair j k hkj.symm,hs]

theorem Law.same_trans (L : Law) (hF : L.FifthBound) {i j k : Col}
    (hij : L.same i j) (hjk : L.same j k) : L.same i k := by
  by_cases hik : i=k
  · exact Or.inl hik
  rcases hjk with h|h
  · subst k; exact hij
  by_cases hkj : k=j
  · subst k; exact hij
  exact Or.inr ((L.entry_swap hF hij (Ne.symm hik) hkj).symm ▸ h)

theorem Law.block_eq (L : Law) (hF : L.FifthBound) {i j : Col}
    (h : L.same i j) : L.block i=L.block j := by
  ext k
  simp only [L.block_iff]
  exact ⟨L.same_trans hF (L.same_symm h),L.same_trans hF h⟩

theorem Law.block_self (L : Law) (i : Col) : i∈L.block i := (L.block_iff i i).mpr (L.same_refl i)

theorem Law.block_card_ne (L : Law) (i : Col) : ((L.block i).card:ℚ)≠0 :=
  ne_of_gt (by exact_mod_cast (Finset.card_pos.mpr ⟨i,L.block_self i⟩))

theorem Law.not_same_neg (L : Law) {i j : Col} (h : ¬L.same i j) : L.entry i j≤ -1 := by
  have he : i≠j := fun e => h (Or.inl e)
  have hn : ¬ 0<L.entry i j := fun e => h (Or.inr e)
  obtain ⟨q,_,_,hodd,hq⟩ := L.pairRange i j he
  have hs : L.entry i j=q := by
    rw [L.entry_pair i j he,hq,Int.cast_mul]
    norm_num
  have hq' : q≤0 := by
    have hh : (q:ℚ)≤0 := by rw [←hs]; exact le_of_not_gt hn
    exact_mod_cast hh
  have hq'' : q≤ -1 := by omega
  rw [hs]
  exact_mod_cast hq''

noncomputable def Law.mean (L : Law) (v : Vec) (i : Col) : ℚ :=
  (∑ j ∈ L.block i, v j)/(L.block i).card

theorem Law.mean_same (L : Law) (hF : L.FifthBound) (v : Vec) {i j : Col} (h : L.same i j) :
    L.mean v i=L.mean v j := by simp only [mean,L.block_eq hF h]

private theorem Law.average_entry (L : Law) (hF : L.FifthBound) (i k : Col) :
    L.mean (L.entry i) k = L.mean (L.entry k) i := by
  by_cases h : L.same i k
  · rw [L.mean_same hF (L.entry i) (L.same_symm h)]
    unfold mean
    rw [L.block_eq hF h]
    have hswap : (∑ j ∈ L.block k, L.entry i j)=(∑ j ∈ L.block k, L.entry k j) := by
      by_cases hik : i=k
      · subst k; rfl
      have hai : i∈L.block k := (L.block_iff k i).mpr (L.same_symm h)
      have hak : k∈L.block k := L.block_self k
      have hi' : i ∈ (L.block k).erase k := Finset.mem_erase.mpr ⟨hik,hai⟩
      rw [←Finset.sum_erase_add _ _ hak,←Finset.sum_erase_add _ _ hi']
      have hsub : (∑ j ∈ ((L.block k).erase k).erase i, L.entry i j) =
          ∑ j ∈ ((L.block k).erase k).erase i,L.entry k j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact L.entry_swap hF h (Finset.mem_erase.mp hj).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      -- Expand the right-hand sum at the same two coordinates.
      have H := Finset.sum_erase_add (L.block k) (L.entry k) hak
      have H' := Finset.sum_erase_add ((L.block k).erase k) (L.entry k) hi'
      rw [hsub,L.entry_diag,L.entry_symm i k]
      rw [L.entry_diag] at H
      linarith only [H,H']
    -- After rewriting the block, the two averages have equal numerators.
    exact congrArg (fun z : ℚ => z/(L.block k).card) hswap
  · have he (j : Col) (hj : j∈L.block k) : L.entry i j=L.entry i k := by
      have hs := (L.block_iff k j).mp hj
      have hji : i≠j := fun he => h (he ▸ L.same_symm hs)
      have hik : i≠k := fun he => h (Or.inl he)
      rw [L.entry_symm i j,L.entry_symm i k]
      exact L.entry_swap hF (L.same_symm hs) hji hik
    have he' (j : Col) (hj : j∈L.block i) : L.entry k j=L.entry k i := by
      have hs := (L.block_iff i j).mp hj
      have hjk : k≠j := fun he => h (he ▸ hs)
      have hki : k≠i := fun he => h (Or.inl he.symm)
      rw [L.entry_symm k j,L.entry_symm k i]
      exact L.entry_swap hF (L.same_symm hs) hjk hki
    unfold mean
    rw [Finset.sum_congr (s₁:=L.block k) rfl he,Finset.sum_congr (s₁:=L.block i) rfl he']
    simp only [Finset.sum_const,nsmul_eq_mul,L.entry_symm i k]
    field_simp [L.block_card_ne i,L.block_card_ne k]

private theorem Law.mean_coeff (L : Law) (v : Vec) (i : Col) :
    L.mean v i=∑ j, if L.same i j then v j/(L.block i).card else 0 := by
  rw [←Finset.sum_filter]
  simp only [mean,div_eq_mul_inv,Finset.sum_mul,block]

theorem Law.mean_gram (L : Law) (hF : L.FifthBound) (v : Vec) (i : Col) :
    L.gram (L.mean v) i = L.mean (L.gram v) i := by
  have hl : L.gram (L.mean v) i=∑ k,L.mean (L.entry i) k*v k := by
    rw [L.gram_apply]
    simp_rw [L.mean_coeff v,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [L.mean_coeff,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : L.same k j
    · have he := L.same_symm h
      rw [ite_eq_left h,ite_eq_left he,L.block_eq hF h]
      ring
    · have he : ¬ L.same j k := h ∘ (fun hs => L.same_symm hs)
      rw [ite_eq_right h,ite_eq_right he,mul_zero,zero_mul]
  have hr : L.mean (L.gram v) i=∑ k,L.mean (L.entry k) i*v k := by
    unfold mean
    simp only [L.gram_apply,div_eq_mul_inv,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro j _
    rw [L.entry_symm j k]
    ring
  rw [hl,hr]
  exact Finset.sum_congr rfl (fun k _ => by rw [L.average_entry hF])

#print axioms Law.mean_gram
end Zaremsky.QuarterArray
