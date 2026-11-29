import ZaremskyQuarterGram

namespace Zaremsky.QuarterArray
open scoped BigOperators

private def total : Vec →ₗ[ℚ] ℚ := form (fun _ => 1)

private theorem total_apply (v : Vec) : total v=∑ j, v j := by simp [total]

private theorem Law.row_as_sum (L : Law) (r : Row) (v : Vec) :
    form (L.qrow r) v = total v-2*(∑ i ∈ Finset.univ.filter (fun i => L.y r i= -1), v i) := by
  rw [form_apply,total_apply,Finset.sum_filter,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases L.sign r i with h|h
  · simp [qrow,h]
  · simp [qrow,h]; ring

private theorem Law.row_vanish (L : Law) (v : Vec) (i : Col) (r : Row)
    (hv : L.gram v=0) (hi : v i=0) (hr : L.y r i= -1) : form (L.qrow r) v=0 := by
  have hz := L.conditional_quad i v hi
  rw [hv,map_zero,mul_zero] at hz
  have hr' : r ∈ L.negRows i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩
  have hs := Finset.single_le_sum (fun r' _ => sq_nonneg (form (L.qrow r') v)) hr'
  rw [←hz] at hs
  exact eq_zero_of_pow_eq_zero (le_antisymm hs (sq_nonneg _))

private theorem Law.all_rows_vanish (L : Law) (u v : Vec) (hu : L.gram u=0)
    (hv : L.gram v=0) (hU : total u≠0) (hV : total v=0) :
    ∀ r, form (L.qrow r) v=0 := by
  intro r
  let U := form (L.qrow r) u
  let V := form (L.qrow r) v
  let S := Finset.univ.filter (fun i => L.y r i= -1)
  have hid (i : Col) (hi : i ∈ S) : u i*V=v i*U := by
    have hr := (Finset.mem_filter.mp hi).2
    let w : Vec := u i • v-v i • u
    have hw : L.gram w=0 := by simp [w,hv,hu]
    have hwi : w i=0 := by
      change u i*v i-v i*u i=0
      ring
    have he := L.row_vanish w i r hw hwi hr
    simp only [w,map_sub,map_smul,smul_eq_mul] at he
    exact sub_eq_zero.mp he
  have he := Finset.sum_congr (s₁:=S) rfl hid
  simp only [←Finset.sum_mul] at he
  have hUr := L.row_as_sum r u
  have hVr := L.row_as_sum r v
  change U=total u-2*(∑ i ∈ S,u i) at hUr
  change V=total v-2*(∑ i ∈ S,v i) at hVr
  rw [hV] at hVr
  have h : total u*V=0 := by
    linear_combination 2*he - V*hUr + U*hVr
  exact (mul_eq_zero.mp h).resolve_left hU

private theorem Law.gram_simplify (L : Law) (v : Vec) (j : Col) :
    L.gram v j = (∑ r,L.qrow r j*form (L.qrow r) v)/4-v j := by
  classical
  have h (i : Col) : L.entry j i*v i =
      (∑ r,L.qrow r j*(L.qrow r i*v i))/4-(if j=i then v i else 0) := by
    have he (r : Row) : L.qrow r j*(L.qrow r i*v i)=(L.qrow r j*L.qrow r i)*v i := by ring
    rw [entry]
    simp only [he,←Finset.sum_mul]
    by_cases hi : j=i <;> simp only [hi,ite_true,ite_false,sub_zero] <;> ring
  simp_rw [Law.gram_apply,h]
  simp only [Finset.sum_sub_distrib,div_eq_mul_inv,←Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [←Finset.mul_sum,←form_apply]
  have ht : (∑ i : Col, if j=i then v i else 0)=v j := by
    rw [Finset.sum_eq_single j]
    · exact ite_eq_left rfl
    · exact fun i _ hi => ite_eq_right (Ne.symm hi)
    · simp
  rw [ht]

private theorem Law.rows_detect (L : Law) (v : Vec) (hv : L.gram v=0)
    (hr : ∀ r, form (L.qrow r) v=0) : v=0 := by
  funext j
  have he := L.gram_simplify v j
  rw [hv] at he
  simp only [hr,mul_zero,Finset.sum_const_zero,zero_div,zero_sub,Pi.zero_apply] at he
  exact neg_eq_zero.mp he.symm

/-- All nullvectors of the Gram matrix sum to zero. This proof stays
over rationals and uses a kernel of dimension at least two, not an
orthogonal projection or a floating-point rank computation. -/
theorem Law.kernel_zero_sum (L : Law) (u : Vec) (hu : L.gram u=0) :
    (∑ i,u i)=0 := by
  by_contra hU
  have hU' : total u≠0 := by rwa [total_apply]
  let W := LinearMap.ker L.gram
  let T := total.comp W.subtype
  have hd : 5≤Module.finrank ℚ W := (L.gram_psd_dim).2
  have ht := T.finrank_range_add_finrank_ker
  have hb : Module.finrank ℚ (LinearMap.range T)≤1 := by
    simpa only [Module.finrank_self] using (LinearMap.range T).finrank_le
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (show 1≤Module.finrank ℚ (LinearMap.ker T) by omega))
  let v : Vec := z.val
  have hv : L.gram v=0 := LinearMap.mem_ker.mp z.property
  have hs : total v=0 := LinearMap.mem_ker.mp hz
  have he := L.rows_detect v hv (L.all_rows_vanish u v hu hv hU' hs)
  exact hz0 (Subtype.ext he)

#print axioms Law.kernel_zero_sum
end Zaremsky.QuarterArray
