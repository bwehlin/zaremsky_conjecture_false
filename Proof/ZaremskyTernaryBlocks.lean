import ZaremskyTernaryGramRank
import ZaremskyTernaryModel

namespace Zaremsky.TernaryBlocks
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.TernaryModel
open Zaremsky.TernaryGramRank (gram gram_eval columns nullity)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G]
  [DecidableEq G] [Fintype R]

abbrev Off (i : Index) := {j : Index // j≠i}

def offY (M : Model G R) (i : Index) (r : R) (j : Off i) : T := M.Y r j.val
def offW (M : Model G R) (i : Index) (r : R) : T := M.Y r i
def size (M : Model G R) (i : Index) (a : G) : Nat :=
  (Finset.univ.filter (fun j : Off i=>M.v j.val=a)).card

-- `;` would fail: some `<;>` branches close early, which the linter misses.
set_option linter.unusedTactic false in
theorem gram_apply (M : Model G R) (i : Index) (hi : M.v i≠0) (l : Off i→T) (j : Off i) :
    gram (offY M i) (offW M i) l j =
      l j + M.t i*M.t j.val * ∑ k : Off i, if M.v k.val=M.v j.val+M.v i then M.t k.val*l k else 0 := by
  classical
  have h (k : Off i) : (∑ r,offW M i r*offY M i r j*offY M i r k)=
      (if j=k then 1 else 0)+(if M.v k.val=M.v j.val+M.v i then M.t i*M.t j.val*M.t k.val else 0) := by
    by_cases hk : j=k
    · subst k
      have hne : M.v j.val≠M.v j.val+M.v i := fun h=>hi
        (add_left_cancel (h.symm.trans (add_zero _).symm))
      simp only [ite_true,ite_eq_right hne,add_zero,offW,offY,mul_assoc,M.ysq,mul_one,M.first,hi,ite_false]
    · rw [ite_eq_right hk,zero_add]
      change (∑ r,M.Y r i*M.Y r j.val*M.Y r k.val)=_
      rw [M.third i j.val k.val j.property.symm k.property.symm (fun h=>hk (Subtype.ext h)),
        add_comm (M.v i)]
  rw [gram_eval]
  simp only [h,add_mul,Finset.sum_add_distrib]
  congr 1
  · simp [ite_mul]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> (simp <;> ring)

/-- A recovery block is singular when its multiplicities multiply to
one in the ternary field. -/
def block (M : Model G R) (i : Index) (a : G) (j : Off i) : T :=
  if M.v j.val=a then M.t j.val
  else if M.v j.val=a+M.v i then -M.t i*(size M i a:T)*M.t j.val else 0

private theorem block_sum (M : Model G R) (i : Index) (hi : M.v i≠0) (a b : G) :
    (∑ k : Off i, if M.v k.val=b then M.t k.val*block M i a k else 0) =
      if b=a then (size M i a:T)
      else if b=a+M.v i then -M.t i*(size M i a:T)*(size M i b:T) else 0 := by
  classical
  have hne : a≠a+M.v i := fun h=>hi (add_left_cancel (h.symm.trans (add_zero _).symm))
  by_cases ha : b=a
  · subst b
    rw [ite_eq_left rfl]
    have h (k : Off i) : (if M.v k.val=a then M.t k.val*block M i a k else 0)=
        if M.v k.val=a then 1 else 0 := by
      by_cases h : M.v k.val=a <;> simp [block,h,M.tsq]
    simp only [h,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,size]
  by_cases hb : b=a+M.v i
  · rw [ite_eq_right ha,ite_eq_left hb]
    have h (k : Off i) : (if M.v k.val=b then M.t k.val*block M i a k else 0)=
        if M.v k.val=b then -M.t i*(size M i a:T) else 0 := by
      by_cases hc : M.v k.val=b
      · have hd : M.v k.val≠a := fun h=>ha (hc.symm.trans h)
        rw [ite_eq_left hc,ite_eq_left hc,block,ite_eq_right hd,ite_eq_left (hc.trans hb)]
        have hsq := M.tsq k.val
        linear_combination (-M.t i*(size M i a:T))*hsq
      · simp [hc]
    simp only [h,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    change (size M i b:T)*(-M.t i*(size M i a:T))=
      -M.t i*(size M i a:T)*(size M i b:T)
    ring
  · rw [ite_eq_right ha,ite_eq_right hb]
    apply Finset.sum_eq_zero
    intro k _
    by_cases h : M.v k.val=b
    · rw [ite_eq_left h,block,h,ite_eq_right ha,ite_eq_right hb,mul_zero]
    · rw [ite_eq_right h]

theorem singular_block (M : Model G R) (i : Index) (hi : M.v i≠0) (a : G)
    (hS : (size M i a:T)*(size M i (a+M.v i):T)=1) :
    block M i a∈LinearMap.ker (gram (offY M i) (offW M i)) := by
  classical
  apply LinearMap.mem_ker.mpr
  funext j
  change gram (offY M i) (offW M i) (block M i a) j=0
  rw [gram_apply M i hi,block_sum M i hi]
  have h2 : M.v i+M.v i=0 := binary_add_self _
  have hne : a≠a+M.v i := fun h=>hi (add_left_cancel (h.symm.trans (add_zero _).symm))
  by_cases hA : M.v j.val=a
  · rw [block,ite_eq_left hA,hA,ite_eq_right hne.symm,ite_eq_left rfl]
    linear_combination -(M.t j.val)*(M.t i*M.t i)*hS - M.t j.val*M.tsq i
  by_cases hB : M.v j.val=a+M.v i
  · rw [block,ite_eq_right hA,ite_eq_left hB,hB,add_assoc,h2,add_zero,ite_eq_left rfl]
    ring
  have hA' : M.v j.val+M.v i≠a := fun h=>hB (by
    have H := congrArg (·+M.v i) h
    change M.v j.val+M.v i+M.v i=a+M.v i at H
    rwa [add_assoc,h2,add_zero] at H)
  have hB' : M.v j.val+M.v i≠a+M.v i := fun h=>hA (add_right_cancel h)
  rw [block,ite_eq_right hA,ite_eq_right hB,ite_eq_right hA',ite_eq_right hB',mul_zero,add_zero]

/-- A set of disjoint singular component witnesses supplies at least
that many dimensions in the Gram kernel. -/
theorem blocks_nullity {K : Type*} [Fintype K]
    (M : Model G R) (i : Index) (hi : M.v i≠0) (a : K→G)
    (hInj : Function.Injective a)
    (hDis : ∀ k l,a k≠a l+M.v i)
    (hAt : ∀ k,∃ j : Off i,M.v j.val=a k)
    (hS : ∀ k,(size M i (a k):T)*(size M i (a k+M.v i):T)=1) :
    Fintype.card K≤Module.finrank T ↥(LinearMap.ker (gram (offY M i) (offW M i))) := by
  classical
  let W := LinearMap.ker (gram (offY M i) (offW M i))
  let u (k : K) : W := ⟨block M i (a k),singular_block M i hi _ (hS k)⟩
  let B : (K→T)→ₗ[T] W := {
    toFun := fun l=>∑ k,l k • u k
    map_add' := fun l l'=>by simp [add_smul,Finset.sum_add_distrib]
    map_smul' := fun c l=>by simp [mul_smul,Finset.smul_sum] }
  have hUse (l : K→T) (k : K) (j : Off i) (hj : M.v j.val=a k) :
      (B l).val j=l k*M.t j.val := by
    have hVal : (B l).val=∑ k,l k • (u k).val := by
      change W.subtype (∑ k,l k • u k)=_
      rw [map_sum]
      simp only [map_smul]
      rfl
    rw [hVal,Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul]
    change (∑ k,l k*block M i (a k) j)=_
    rw [Finset.sum_eq_single k]
    · rw [block,ite_eq_left hj]
    · intro k' _ hk
      have hn : M.v j.val≠a k' := fun h=>hk (hInj (h.symm.trans hj))
      have hn' : M.v j.val≠a k'+M.v i := fun h=>hDis k k' (hj.symm.trans h)
      rw [block,ite_eq_right hn,ite_eq_right hn',mul_zero]
    · simp
  have hI : Function.Injective B := by
    intro l l' he
    funext k
    obtain ⟨j,hj⟩ := hAt k
    have h := congrArg (fun w : W=>w.val j) he
    change (B l).val j=(B l').val j at h
    rw [hUse l k j hj,hUse l' k j hj] at h
    apply mul_right_cancel₀ _ h
    intro hZ
    have H := M.tsq j.val
    rw [hZ,zero_mul] at H
    exact zero_ne_one H
  have h := LinearMap.finrank_le_finrank_of_injective (f:=B) hI
  rwa [Module.finrank_fintype_fun_eq_card] at h

#print axioms singular_block
#print axioms blocks_nullity
end Zaremsky.TernaryBlocks
