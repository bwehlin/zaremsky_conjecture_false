import ZaremskyTernarySamples

namespace Zaremsky.TernaryGramRank
open scoped BigOperators
open Zaremsky.AffineBaseline

abbrev T := ZMod 3

variable {I R : Type*} [Fintype I] [Fintype R]

def columns (Y : R→I→T) : (I→T)→ₗ[T] (R→T) where
  toFun x r := ∑ i,Y r i*x i
  map_add' x y := by funext r; simp [mul_add,Finset.sum_add_distrib]
  map_smul' a x := by funext r; simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

def transpose (Y : R→I→T) (w : R→T) : (R→T)→ₗ[T] (I→T) where
  toFun x i := ∑ r,w r*Y r i*x r
  map_add' x y := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by funext i; simp [smul_eq_mul,Finset.mul_sum,mul_left_comm]

def gram (Y : R→I→T) (w : R→T) : (I→T)→ₗ[T] (I→T) := (transpose Y w).comp (columns Y)

theorem gram_eval (Y : R→I→T) (w : R→T) (l : I→T) (i : I) :
    gram Y w l i=∑ j,(∑ r,w r*Y r i*Y r j)*l j := by
  change (∑ r,w r*Y r i*(∑ j,Y r j*l j))=_
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

private def dualDot (w : R→T) : (R→T)→ₗ[T] Module.Dual T (R→T) where
  toFun x := {
    toFun := fun y=>∑ r,w r*x r*y r
    map_add' y z := by simp [mul_add,Finset.sum_add_distrib]
    map_smul' a y := by simp [smul_eq_mul,Finset.mul_sum,mul_left_comm] }
  map_add' x y := by ext z; simp [mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by ext z; simp [smul_eq_mul,Finset.mul_sum,mul_left_comm,mul_assoc]

private theorem dot_injective (w : R→T) (hw : ∀ r,w r≠0) :
    Function.Injective (dualDot w) := by
  classical
  intro x y he
  funext r
  let e : R→T := Pi.single r 1
  have h := congrArg (fun f : Module.Dual T (R→T)=>f e) he
  change (∑ k,w k*x k*e k)=∑ k,w k*y k*e k at h
  simp [e,Pi.single_apply,mul_ite] at h
  exact h.resolve_right (hw r)

/-- A signed nondegenerate ambient form allows at most two extra
Gram-null directions for fourteen columns in sixteen sample rows,
plus twice the actual column nullity. -/
theorem nullity (Y : R→I→T) (w : R→T) (hw : ∀ r,w r≠0) :
    Module.finrank T ↥(LinearMap.ker (gram Y w)) + Fintype.card I ≤
      Fintype.card R+2*Module.finrank T ↥(LinearMap.ker (columns Y)) := by
  let X := columns Y
  let S := LinearMap.ker (gram Y w)
  let L := (dualDot w).comp (X.comp S.subtype)
  have hr : LinearMap.range L≤(LinearMap.range X).dualAnnihilator := by
    rintro _ ⟨l,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨m,rfl⟩
    change (∑ r,w r*(X l.val r)*(X m r))=0
    have hG := LinearMap.mem_ker.mp l.property
    have h (j : I) : (∑ r,w r*Y r j*X l.val r)=0 := congrFun hG j
    have he : (∑ r,w r*(X l.val r)*(X m r))=
        ∑ j,(∑ r,w r*Y r j*(X l.val r))*m j := by
      change (∑ r,w r*(X l.val r)*(∑ j,Y r j*m j))=_
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      congr 1
      funext j
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [he]
    simp [h]
  have hK (l : LinearMap.ker L) : l.val.val∈LinearMap.ker X := by
    apply LinearMap.mem_ker.mpr
    apply dot_injective w hw
    have h : dualDot w (X l.val.val)=0 := LinearMap.mem_ker.mp l.property
    exact h.trans (map_zero _).symm
  let toK : ↥(LinearMap.ker L)→ₗ[T] ↥(LinearMap.ker X) := {
    toFun := fun l=>⟨l.val.val,hK l⟩
    map_add' := fun _ _=>Subtype.ext rfl
    map_smul' := fun _ _=>Subtype.ext rfl }
  have hKi : Function.Injective toK := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q : ↥(LinearMap.ker X)=>q.val) h
  have h₁ := Submodule.finrank_mono hr
  have h₂ := LinearMap.finrank_le_finrank_of_injective (f:=toK) hKi
  have h₃ := LinearMap.finrank_range_add_finrank_ker L
  have h₄ := LinearMap.finrank_range_add_finrank_ker X
  have h₅ := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range X)
  change Module.finrank T ↥(LinearMap.range X)+Module.finrank T ↥(LinearMap.ker X)=
    Module.finrank T (I→T) at h₄
  rw [Module.finrank_fintype_fun_eq_card] at h₄ h₅
  change Module.finrank T ↥S+Fintype.card I≤Fintype.card R+2*Module.finrank T ↥(LinearMap.ker X)
  omega

#print axioms nullity
end Zaremsky.TernaryGramRank
