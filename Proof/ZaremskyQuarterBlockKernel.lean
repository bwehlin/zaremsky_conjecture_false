import ZaremskyQuarterBlocks

namespace Zaremsky.QuarterArray
open scoped BigOperators

theorem Law.good_iff_entry (L : Law) (i j : Col) :
    L.good i j ↔ i≠j ∧ L.entry i j=5 := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    rw [L.entry_pair i j h.1,h.2]
    norm_num
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    rw [L.entry_pair i j h] at h'
    have he : (↑(∑ r,L.y r i*L.y r j):ℚ)=20 := by linarith only [h']
    exact_mod_cast he

private theorem Law.block_kernel_trivial (L : Law) (v : Vec)
    (hk : L.gram v=0) (hSame : ∀ i j, L.same i j → v i=v j) : v=0 := by
  classical
  by_contra hn
  have hs := L.kernel_zero_sum v hk
  have hp : ∃ i, 0 < v i := by
    by_contra! hh
    have hz (i : Col) : v i=0 := by
      have hb := Finset.single_le_sum (s:=Finset.univ) (f:=fun j => -v j)
        (fun j _ => neg_nonneg.mpr (hh j)) (Finset.mem_univ i)
      rw [Finset.sum_neg_distrib,hs,neg_zero] at hb
      change -v i≤0 at hb
      exact le_antisymm (hh i) (by linarith only [hb])
    exact hn (funext hz)
  have hm : ∃ j, v j < 0 := by
    by_contra! hh
    have hz (j : Col) : v j=0 := by
      have hb := Finset.single_le_sum (s:=Finset.univ) (fun i _ => hh i) (Finset.mem_univ j)
      rw [hs] at hb
      exact le_antisymm hb (hh j)
    exact hn (funext hz)
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hm
  let w : Vec := fun i => |v i|
  let gap (a b : Col) : ℚ := L.entry a b * (v a*v b-w a*w b)
  have hg (a b : Col) : 0≤gap a b := by
    by_cases he : L.same a b
    · have hz := hSame a b he
      simp only [gap,w,hz,←abs_mul,abs_of_nonneg (mul_self_nonneg (v b)),sub_self,mul_zero]
      exact le_refl _
    · have h := L.not_same_neg he
      have hw : v a*v b ≤ w a*w b := by dsimp [w]; rw [←abs_mul]; exact le_abs_self _
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [h]) (sub_nonpos.mpr hw)
  have hij : ¬L.same i j := fun h => (ne_of_gt ((lt_trans hj hi))) (hSame i j h)
  have hpos : 0<gap i j := by
    have h := L.not_same_neg hij
    have h' : v i*v j < 0 := mul_neg_of_pos_of_neg hi hj
    have he : v i*v j-w i*w j < 0 := by
      dsimp [w]
      rw [←abs_mul,abs_of_neg h']
      linarith only [h']
    exact mul_pos_of_neg_of_neg (by linarith only [h]) he
  have hle : gap i j≤∑ a : Col, ∑ b : Col, gap a b :=
    (Finset.single_le_sum (fun b _ => hg i b) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => hg a b)) (Finset.mem_univ i))
  have hgap : (∑ a : Col, ∑ b : Col, gap a b)=form v (L.gram v)-form w (L.gram w) := by
    simp only [form_apply,L.gram_apply,Finset.mul_sum,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    dsimp [gap]
    ring
  have hPSD := (L.gram_psd_dim).1 w
  rw [hgap,hk,map_zero,zero_sub] at hle
  linarith only [hPSD,hle,hpos]

theorem Law.kernel_block_sum (L : Law) (hF : L.FifthBound) (v : Vec) (hv : L.gram v=0) :
    ∀ i, (∑ j ∈ L.block i,v j)=0 := by
  have hm : L.gram (L.mean v)=0 := by
    funext i
    rw [L.mean_gram hF,hv,Law.mean]
    simp
  have hz := L.block_kernel_trivial (L.mean v) hm (fun _ _ h => L.mean_same hF v h)
  intro i
  have he := congrFun hz i
  change (∑ j ∈ L.block i,v j)/(L.block i).card=0 at he
  exact (div_eq_zero_iff.mp he).resolve_right (L.block_card_ne i)

private theorem Law.kernel_same_unless_good (L : Law) (hF : L.FifthBound) (v : Vec)
    (hv : L.gram v=0) {i j : Col} (hs : L.same i j) (hn : ¬L.good i j) : v i=v j := by
  by_cases hij : i=j
  · subst j; rfl
  have hn' : L.entry i j≠5 := fun e => hn ((L.good_iff_entry i j).mpr ⟨hij,e⟩)
  have he (k : Col) : (L.entry i k-L.entry j k)*v k=
      (if k=i then (5-L.entry i j)*v i else 0) -
        (if k=j then (5-L.entry i j)*v j else 0) := by
    by_cases hi : k=i
    · subst k
      rw [ite_eq_left rfl,ite_eq_right hij,sub_zero,L.entry_diag,L.entry_symm j i]
    by_cases hj : k=j
    · subst k
      rw [ite_eq_left rfl,ite_eq_right (Ne.symm hij),zero_sub,L.entry_diag]
      ring
    rw [ite_eq_right hi,ite_eq_right hj,L.entry_swap hF hs hi hj,sub_self,zero_mul,sub_self]
  have H : (∑ k,(L.entry i k-L.entry j k)*v k)=0 := by
    simp only [sub_mul,Finset.sum_sub_distrib,←L.gram_apply,hv,Pi.zero_apply,sub_self]
  rw [Finset.sum_congr rfl (fun k _ => he k)] at H
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at H
  have h : (5-L.entry i j)*(v i-v j)=0 := by linear_combination H
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hn')))

theorem Law.kernel_support (L : Law) (hF : L.FifthBound) (v : Vec) (hv : L.gram v=0)
    (i : Col) (hn : ¬L.covered i) : v i=0 := by
  have h (j : Col) (hj : j∈L.block i) : v j=v i :=
    (L.kernel_same_unless_good hF v hv ((L.block_iff i j).mp hj) (fun h => hn ⟨j,h⟩)).symm
  have hz := L.kernel_block_sum hF v hv i
  rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (L.block_card_ne i)

theorem Law.good_of_same_good (L : Law) (hF : L.FifthBound) {i j k : Col}
    (h : L.good i j) (hs : L.same i k) (hki : k≠i) : L.good i k := by
  by_cases hkj : k=j
  · rwa [hkj]
  have h₀ := (L.good_iff_entry i j).mp h
  have h₁ : L.same i j := Or.inr (by rw [h₀.2]; norm_num)
  have h₂ := L.same_trans hF (L.same_symm hs) h₁
  apply (L.good_iff_entry i k).mpr
  refine ⟨hki.symm,?_⟩
  rw [L.entry_symm i k,L.entry_swap hF h₂ hki.symm h₀.1,L.entry_symm j i,h₀.2]

#print axioms Law.kernel_block_sum
#print axioms Law.kernel_support
end Zaremsky.QuarterArray
