import ZaremskyWeightedBent

namespace Zaremsky.WeightedBase
open scoped BigOperators

variable {T : Type*} [Fintype T]

noncomputable section
local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

def edgeMass (nu : T → ℚ) (R : T → T → Prop) : ℚ := by
  classical exact ∑ x, ∑ y, if R x y then nu x*nu y else 0

def neighborMass (nu : T → ℚ) (R : T → T → Prop) (x : T) : ℚ := by
  classical exact ∑ y, if R x y then nu y else 0

/-- A triangle-free graph on an arbitrary mass-six measure has
ordered edge mass at most 18. -/
theorem triangle_free_edge_mass (nu : T → ℚ) (R : T → T → Prop)
    (hn : ∀ x, 0≤nu x) (hMass : ∑ x, nu x=6)
    (hSym : ∀ x y, R x y ↔ R y x) (hTri : ∀ x y z, R x y → R x z → ¬ R y z) :
    edgeMass nu R≤18 := by
  classical
  let d := neighborMass nu R
  let s := ∑ x, nu x*d x
  have hEq : edgeMass nu R=s := by
    unfold edgeMass s d neighborMass
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : R x y <;> simp [h]
  have hd (x y : T) (hxy : R x y) : d x+d y≤6 := by
    unfold d neighborMass
    rw [← Finset.sum_add_distrib,← hMass]
    apply Finset.sum_le_sum
    intro z _
    by_cases hx : R x z
    · have hy := hTri x y z hxy hx
      simp [hx,hy]
    · by_cases hy : R y z <;> simp [hx,hy,hn z]
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => show (if R x y then nu x*nu y*(d x+d y) else 0) ≤
        6*(if R x y then nu x*nu y else 0) from by
      by_cases h : R x y
      · simp only [h,ite_true]
        exact (mul_le_mul_of_nonneg_left (hd x y h) (mul_nonneg (hn x) (hn y))).trans_eq (mul_comm _ _)
      · simp [h]))
  have hx (x y : T) :
      (if R x y then nu x*nu y*(d x+d y) else 0) =
        nu x*d x*(if R x y then nu y else 0)+nu y*d y*(if R y x then nu x else 0) := by
    have h := hSym x y
    by_cases h' : R x y
    · simp only [h',h.mp h',ite_true]
      ring
    · have h'' : ¬R y x := fun h2 => h' (h.mpr h2)
      simp [h',h'']
  have hLeft :
      (∑ x, ∑ y, if R x y then nu x*nu y*(d x+d y) else 0) =
        2*(∑ x, nu x*d x^2) := by
    simp only [hx,Finset.sum_add_distrib]
    rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun x y => nu y*d y*(if R y x then nu x else 0))]
    simp only [← Finset.mul_sum]
    have hδ (x : T) : nu x*d x*(∑ y, if R x y then nu y else 0)=nu x*d x^2 := by
      change nu x*d x*d x=nu x*d x^2
      ring
    simp only [hδ]
    ring
  have hRight : (∑ x, ∑ y, 6*(if R x y then nu x*nu y else 0))=6*s := by
    simp only [← Finset.mul_sum]
    change 6*edgeMass nu R=6*s
    rw [hEq]
  change _ ≤ _ at hS
  rw [hLeft,hRight] at hS
  have hC : s^2 ≤ 6*(∑ x, nu x*d x^2) := by
    have hc : (∑ x, nu x*d x)^2 ≤ (∑ x,nu x)*(∑ x,nu x*d x^2) :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun x _ => hn x) (fun x _ => mul_nonneg (hn x) (sq_nonneg (d x)))
        (fun x _ => le_of_eq (by ring))
    simpa only [hMass,s] using hc
  rw [hEq]
  by_contra! H
  have hp := mul_pos (show 0<s by linarith) (show 0<s-18 by linarith)
  nlinarith only [hS,hC,hp]

variable {P : Type*} [Fintype P]

/-- The exact first bent-energy input. The fifteen signs each have
weighted first moment ±1; the exceptional edges are triangle-free. -/
theorem base_bound (nu : T → ℚ) (R : T → T → Prop) (test : P → T → ℚ)
    (kernel : T → T → ℚ) (hP : Fintype.card P=15)
    (hn : ∀ x, 0≤nu x) (hMass : ∑ x, nu x=6)
    (hSym : ∀ x y, R x y ↔ R y x) (hTri : ∀ x y z, R x y → R x z → ¬ R y z)
    (hTest : ∀ i, (∑ x, nu x*test i x)^2=1)
    (hKernel : ∀ x y, |kernel x y|≤
      6-(∑ i : P, (1-test i x*test i y))/4+(if R x y then 2 else 0)) :
    (∑ x, ∑ y, nu x*nu y*|kernel x y|)≤36*161/48 := by
  have hEdge := triangle_free_edge_mass nu R hn hMass hSym hTri
  have hT (i : P) :
      (∑ x, ∑ y, nu x*nu y*(1-test i x*test i y))=35 := by
    have he (x y : T) : nu x*nu y*(1-test i x*test i y) =
        nu x*nu y-(nu x*test i x)*(nu y*test i y) := by ring
    simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hMass]
    have h := hTest i
    nlinarith
  have hT' :
      (∑ x, ∑ y, nu x*nu y*(∑ i : P, (1-test i x*test i y)))=525 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hh (y : T) :
        (∑ x, ∑ i : P, nu x*nu y*(1-test i x*test i y)) =
        ∑ i : P, ∑ x, nu x*nu y*(1-test i x*test i y) := Finset.sum_comm
    simp only [hh]
    rw [Finset.sum_comm]
    have hhi (i : P) :
        (∑ y, ∑ x, nu x*nu y*(1-test i x*test i y))=35 := by
      rw [Finset.sum_comm]
      exact hT i
    simp only [hhi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hP]
    norm_num
  have hLeft :=
    Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
      Finset.sum_le_sum (s:=Finset.univ) (fun y _ =>
        mul_le_mul_of_nonneg_left (hKernel x y) (mul_nonneg (hn x) (hn y))))
  have H (x y : T) :
      nu x*nu y*(6-(∑ i : P, (1-test i x*test i y))/4+(if R x y then 2 else 0)) =
      6*(nu x*nu y)-(nu x*nu y*(∑ i : P, (1-test i x*test i y)))/4+
        2*(if R x y then nu x*nu y else 0) := by
    by_cases h : R x y <;> simp only [h,ite_true,ite_false,mul_zero] <;> ring
  simp only [H] at hLeft
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,div_eq_mul_inv,← Finset.sum_mul] at hLeft
  simp only [Finset.sum_sub_distrib] at hT'
  rw [hMass,hT'] at hLeft
  change _ ≤ 6*(6*6)-525*(4:ℚ)⁻¹+2*edgeMass nu R at hLeft
  norm_num at hLeft
  linarith only [hEdge,hLeft]

#print axioms triangle_free_edge_mass
#print axioms base_bound
end
end Zaremsky.WeightedBase
