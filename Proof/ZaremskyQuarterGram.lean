import ZaremskyQuarterSwap
import Mathlib.LinearAlgebra.Dimension.RankNullity

namespace Zaremsky.QuarterArray
open scoped BigOperators
abbrev Vec := Col → ℚ

def form (a : Vec) : Vec →ₗ[ℚ] ℚ where
  toFun v := ∑ j, a j*v j
  map_add' v w := by
    change (∑ j,a j*(v j+w j))=(∑ j,a j*v j)+(∑ j,a j*w j)
    simp only [mul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    change (∑ j,a j*(c*v j))=c*(∑ j,a j*v j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def Law.qrow (L : Law) (r : Row) : Vec := fun i => L.y r i

def Law.entry (L : Law) (i j : Col) : ℚ :=
  (∑ r, L.qrow r i*L.qrow r j)/4-(if i=j then 1 else 0)

def Law.gram (L : Law) : Vec →ₗ[ℚ] Vec := LinearMap.pi (fun i => form (L.entry i))

@[simp] theorem form_apply (a v : Vec) : form a v = ∑ j,a j*v j := rfl

@[simp] theorem Law.gram_apply (L : Law) (v : Vec) (i : Col) :
    L.gram v i = ∑ j,L.entry i j*v j := rfl

theorem Law.entry_symm (L : Law) (i j : Col) : L.entry i j=L.entry j i := by
  simp only [entry,mul_comm (a:=L.qrow _ i)]
  by_cases h : i=j
  · subst j; rfl
  · simp [h,Ne.symm h]

theorem Law.entry_diag (L : Law) (i : Col) : L.entry i i=5 := by
  have hs (r : Row) : L.qrow r i*L.qrow r i=1 := by
    rcases L.sign r i with h|h <;> simp [qrow,h]
  simp only [entry,hs,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,if_pos rfl]
  norm_num

theorem Law.entry_pair (L : Law) (i j : Col) (hij : i≠j) :
    L.entry i j = (↑(∑ r,L.y r i*L.y r j) : ℚ)/4 := by
  simp only [entry,hij,if_false,sub_zero,Int.cast_sum,Int.cast_mul,qrow]

def Law.negRows (L : Law) (i : Col) : Finset Row := Finset.univ.filter (fun r => L.y r i= -1)

theorem Law.neg_count (L : Law) (i : Col) : (L.negRows i).card=10 := by
  have hd (r : Row) : L.y r i=1-2*(if L.y r i= -1 then (1:Int) else 0) := by
    rcases L.sign r i with h|h <;> simp [h]
  have h := L.first i
  rw [Finset.sum_congr rfl (fun r _ => hd r)] at h
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,←Finset.sum_filter] at h
  change (24:Int)-2*(L.negRows i).card=4 at h
  omega

private theorem Law.conditional_entry (L : Law) (i j k : Col) (hij : i≠j) (hik : i≠k) :
    2*L.entry j k = ∑ r ∈ L.negRows i, L.qrow r j*L.qrow r k := by
  by_cases hjk : j=k
  · subst k
    have hf (r : Row) : L.qrow r j*L.qrow r j=1 := by
      rcases L.sign r j with h|h <;> simp [qrow,h]
    simp only [L.entry_diag,hf,Finset.sum_const,nsmul_eq_mul,mul_one,L.neg_count]
    norm_num
  have htr := congrArg (fun z : Int => (z:ℚ)) (L.triple i j k hij hik hjk)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_zero] at htr
  change (∑ r,L.qrow r i*L.qrow r j*L.qrow r k)=0 at htr
  have he (r : Row) : (L.qrow r j*L.qrow r k)-(L.qrow r i*L.qrow r j*L.qrow r k) =
      2*(if L.y r i= -1 then L.qrow r j*L.qrow r k else 0) := by
    rcases L.sign r i with h|h
    · simp [qrow,h]
    · simp [qrow,h]; ring
  have he' := Finset.sum_congr (s₁:=Finset.univ) rfl (fun r _ => he r)
  simp only [Finset.sum_sub_distrib,htr,sub_zero,←Finset.mul_sum,←Finset.sum_filter] at he'
  change (∑ r,L.qrow r j*L.qrow r k)=2*(∑ r ∈ L.negRows i,L.qrow r j*L.qrow r k) at he'
  simp only [entry,hjk,if_false,sub_zero]
  linarith only [he']

theorem Law.conditional_apply (L : Law) (i j : Col) (v : Vec) (hi : v i=0) (hj : j≠i) :
    2*(L.gram v j) = ∑ r ∈ L.negRows i,L.qrow r j*form (L.qrow r) v := by
  simp only [Law.gram_apply,form_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k=i
  · simp [hk,hi]
  have he := L.conditional_entry i j k hj.symm (Ne.symm hk)
  have h (r : Row) : L.qrow r j*(L.qrow r k*v k) = (L.qrow r j*L.qrow r k)*v k := by ring
  simp only [h,←Finset.sum_mul,←he]
  ring

theorem Law.conditional_quad (L : Law) (i : Col) (v : Vec) (hi : v i=0) :
    2*form v (L.gram v) = ∑ r ∈ L.negRows i,(form (L.qrow r) v)^2 := by
  have he (j : Col) :
      2*(v j*L.gram v j) = ∑ r ∈ L.negRows i,(v j*L.qrow r j)*form (L.qrow r) v := by
    by_cases hj : j=i
    · simp [hj,hi]
    · have h := L.conditional_apply i j v hi hj
      have hh (r : Row) : v j*(L.qrow r j*form (L.qrow r) v) =
          (v j*L.qrow r j)*form (L.qrow r) v := by ring
      rw [show 2*(v j*L.gram v j)=v j*(2*(L.gram v j)) by ring,h,Finset.mul_sum]
      simp only [hh]
  conv_lhs => rw [form_apply,Finset.mul_sum,Finset.sum_congr rfl (fun j _ => he j),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [←Finset.sum_mul,(mul_comm (a:=v _)),←form_apply,pow_two]

theorem Law.gram_symm (L : Law) (v w : Vec) : form v (L.gram w)=form w (L.gram v) := by
  simp only [form_apply,Law.gram_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [L.entry_symm i j]
  ring

private theorem Law.negative_dots (L : Law) (i : Col) (v : Vec)
    (hv : v∈(LinearMap.ker L.gram)) (hi : v i=0) :
    ∀ r ∈ L.negRows i, form (L.qrow r) v=0 := by
  have hz := L.conditional_quad i v hi
  rw [LinearMap.mem_ker.mp hv, map_zero, mul_zero] at hz
  intro r hr
  have h := Finset.single_le_sum (fun k _ => sq_nonneg (form (L.qrow k) v)) hr
  rw [←hz] at h
  exact eq_zero_of_pow_eq_zero (le_antisymm h (sq_nonneg _))

theorem Law.gram_psd_dim (L : Law) :
    (∀ v, 0≤form v (L.gram v)) ∧ 5≤Module.finrank ℚ (LinearMap.ker L.gram) := by
  let i : Col := 0
  let Ni := {r // r ∈ L.negRows i}
  let eval (k : Col) :
      Vec →ₗ[ℚ] (ℚ × (ℚ × ({r // r ∈ L.negRows k} → ℚ))) :=
    (LinearMap.proj k).prod (((LinearMap.proj k).comp L.gram).prod
       (LinearMap.pi (fun r : {r // r ∈ L.negRows k} => form (L.qrow r))))
  have hdim : Module.finrank ℚ (ℚ × (ℚ × (Ni → ℚ)))=12 := by
    simp only [Module.finrank_prod,Module.finrank_self,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,L.neg_count,Ni]
  have hh := (eval i).finrank_range_add_finrank_ker
  have hle := (LinearMap.range (eval i)).finrank_le
  change Module.finrank ℚ (LinearMap.range (eval i))≤
    Module.finrank ℚ (ℚ × (ℚ × (Ni → ℚ))) at hle
  rw [hdim] at hle
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hh
  obtain ⟨u,hu,hun⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (show 1≤Module.finrank ℚ (LinearMap.ker (eval i)) by omega))
  have Hu := LinearMap.mem_ker.mp hu
  have Hui : u i=0 := congrArg Prod.fst Hu
  have Hum : L.gram u i=0 := congrArg (fun a : ℚ × (ℚ × (Ni → ℚ)) => a.2.1) Hu
  have Hud (r : Ni) : form (L.qrow r) u=0 :=
    congrArg (fun a : ℚ × (ℚ × (Ni → ℚ)) => a.2.2 r) Hu
  have hker : L.gram u=0 := by
    funext j
    by_cases hj : j=i
    · simpa only [hj, Pi.zero_apply] using Hum
    have h := L.conditional_apply i j u Hui hj
    have hzero : (∑ r ∈ L.negRows i,L.qrow r j*form (L.qrow r) u)=0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [Hud ⟨r,hr⟩,mul_zero]
    rw [hzero] at h
    exact (mul_eq_zero.mp h).resolve_left (by decide)
  have he : ∃ k, u k≠0 := by
    by_contra! he
    exact hun (funext he)
  obtain ⟨k,hk⟩ := he
  let cut (v : Vec) : Vec := v-(v k/u k) • u
  have hcut (v : Vec) : cut v k=0 := by
    change v k-(v k/u k)*u k=0
    field_simp
    ring
  have hi (v : Vec) : L.gram (cut v)=L.gram v := by simp [cut,hker]
  constructor
  · intro v
    have he := L.conditional_quad k (cut v) (hcut v)
    have hq : 0≤form (cut v) (L.gram (cut v)) := by
      linarith only [he,Finset.sum_nonneg (s:=L.negRows k) (fun r _ => sq_nonneg (form (L.qrow r) (cut v)))]
    rw [hi, L.gram_symm (cut v) v, hi] at hq
    exact hq
  · let A : Vec →ₗ[ℚ] ({r // r ∈ L.negRows k} → ℚ) :=
      LinearMap.pi (fun r : {r // r ∈ L.negRows k} =>
        (form (L.qrow r)) - ((form (L.qrow r) u)/(u k)) • LinearMap.proj k)
    have hA (v : Vec) (r : {r // r ∈ L.negRows k}) : A v r=form (L.qrow r) (cut v) := by
      change form (L.qrow r) v - (form (L.qrow r) u)/(u k) * v k = _
      simp only [cut,map_sub,map_smul,smul_eq_mul]
      ring
    have hle : (LinearMap.ker A) ≤ (LinearMap.ker L.gram) := by
      intro v hv
      have hv : A v=0 := LinearMap.mem_ker.mp hv
      have hs (r : {r // r ∈ L.negRows k}) : form (L.qrow r) (cut v)=0 := by
        rw [←hA,hv]
        rfl
      have hzero (j : Col) (hj : j≠k) : L.gram v j=0 := by
        have he := L.conditional_apply k j (cut v) (hcut v) hj
        rw [hi] at he
        have H : (∑ r ∈ L.negRows k,L.qrow r j*form (L.qrow r) (cut v))=0 := by
          apply Finset.sum_eq_zero
          intro r hr
          rw [hs ⟨r,hr⟩,mul_zero]
        rw [H] at he
        exact (mul_eq_zero.mp he).resolve_left (by decide)
      apply LinearMap.mem_ker.mpr
      funext j
      by_cases hj : j=k
      · have he := congrArg (fun z => form u z) (show L.gram v=L.gram v from rfl)
        have h0 : form u (L.gram v)=0 := by rw [L.gram_symm,hker,form_apply]; simp
        have H : form u (L.gram v)=u k*L.gram v k := by
          unfold form
          change (∑ j,u j*L.gram v j)=_
          rw [Finset.sum_eq_single k]
          · intro j _ hj
            rw [hzero j hj,mul_zero]
          · simp
        rw [H] at h0
        rw [hj]
        exact (mul_eq_zero.mp h0).resolve_left hk
      · exact hzero j hj
    have hdim := A.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
    have hle' := (LinearMap.range A).finrank_le
    rw [Module.finrank_fintype_fun_eq_card,Fintype.card_coe,L.neg_count] at hle'
    have hl := Submodule.finrank_mono hle
    omega

#print axioms Law.gram_psd_dim
end Zaremsky.QuarterArray
