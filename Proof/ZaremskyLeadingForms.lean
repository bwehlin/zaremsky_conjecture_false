import ZaremskyTopDerivatives
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.List.FinRange

namespace Zaremsky.LeadingForms
open scoped BigOperators Matrix
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.TopDerivatives

variable {T : Type*} [AddCommGroup T] [Module Bit T]

private theorem add_self_T (t : T) : t+t=0 := by
  have h := add_smul (1:Bit) 1 t
  rw [show (1:Bit)+1=0 by decide,zero_smul,one_smul] at h
  exact h.symm

omit [AddCommGroup T] [Module Bit T] in
private theorem move_to_front {n : Nat} (v : Fin n → T) (i : Fin n) :
    (List.ofFn v).Perm (v i :: ((List.finRange n).erase i).map v) := by
  rw [List.ofFn_eq_map]
  exact (List.perm_cons_erase (List.mem_finRange i)).map v

private theorem erase_length {n : Nat} (i : Fin n) :
    ((List.finRange n).erase i).length+1=n := by
  have h := (List.perm_cons_erase (List.mem_finRange i)).length_eq
  simpa [Nat.add_comm] using h.symm

omit [AddCommGroup T] [Module Bit T] in
private theorem erased_update {n : Nat} (v : Fin n → T) (i : Fin n) (a : T) :
    ((List.finRange n).erase i).map (Function.update v i a) =
      ((List.finRange n).erase i).map v := by
  apply List.map_congr_left
  intro j hj
  have hn : i ∉ (List.finRange n).erase i :=
    (List.nodup_finRange n).not_mem_erase
  exact Function.update_of_ne (fun (he : j=i) => hn (he ▸ hj)) _ _

omit [Module Bit T] in
private theorem iter_update {n : Nat} (v : Fin n → T) (i : Fin n) (a : T)
    (f : T → Bit) :
    iter (List.ofFn (Function.update v i a)) f =
      iter (a :: ((List.finRange n).erase i).map v) f := by
  rw [iter_perm (move_to_front (Function.update v i a) i),Function.update_self,erased_update]

private abbrev canonicalFin (n : Nat) : DecidableEq (Fin n) := inferInstance

def alt {n : Nat} (f : T → Bit) (hf : degree n f) : T [⋀^Fin n]→ₗ[Bit] Bit where
  toFun v := iter (List.ofFn v) f 0
  map_update_add' := by
    intro I v i a b
    have he : I = (canonicalFin n) := Subsingleton.elim _ _
    subst I
    let l := ((List.finRange n).erase i).map v
    have hN : l.length+1=n := by simpa [l] using erase_length i
    obtain ⟨A,hA⟩ := iter_top_add l f (by rwa [hN]) 0
    simp only [iter_update]
    change iter ((a+b)::l) f 0 = iter (a::l) f 0 + iter (b::l) f 0
    rw [← hA,← hA,← hA,map_add]
  map_update_smul' := by
    intro I v i c a
    have he : I = (canonicalFin n) := Subsingleton.elim _ _
    subst I
    let l := ((List.finRange n).erase i).map v
    have hN : l.length+1=n := by simpa [l] using erase_length i
    obtain ⟨A,hA⟩ := iter_top_add l f (by rwa [hN]) 0
    simp only [iter_update]
    change iter ((c • a)::l) f 0 = c • iter (a::l) f 0
    rw [← hA,← hA]
    have hc (c : Bit) : c=0 ∨ c=1 := by revert c; decide
    rcases hc c with rfl|rfl <;> simp
  map_eq_zero_of_eq' v i j h hij := by
    classical
    let l := ((List.finRange n).erase i).map v
    have hj : v i ∈ l := List.mem_map.mpr
      ⟨j,(List.mem_erase_of_ne hij.symm).mpr (List.mem_finRange j),h.symm⟩
    rw [iter_perm (move_to_front v i),iter_perm ((List.perm_cons_erase hj).cons (v i)),
      iter_repeat _ (add_self_T _)]

private def coordinate {n : Nat} (i : Fin n) : (Fin n → Bit) →+ Bit :=
  ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩

def affineProduct {n : Nat} (A : Fin n → Bit) (x : Fin n → Bit) : Bit :=
  ∏ i, (A i+x i)

private def tail (n : Nat) : (Fin (n+1) → Bit) →+ (Fin n → Bit) :=
  ⟨⟨fun x i => x i.succ,rfl⟩,fun _ _ => rfl⟩

theorem affineProduct_degree (n : Nat) (A : Fin n → Bit) : degree n (affineProduct A) := by
  induction n with
  | zero =>
    have he : affineProduct A = fun _ => 1 := by funext x; simp [affineProduct]
    rw [he]
    exact degree_const 0 1
  | succ n ih =>
    have h := degree_affine_pull n (ih (A ∘ Fin.succ)) (tail n) 0
    simp only [zero_add] at h
    have H := degree_add (n+1) (degree_weak n (degree_scale n h (A 0)))
      (degree_mul_linear n h (coordinate (0 : Fin (n+1))))
    convert H using 1
    funext x
    change affineProduct A x = A 0*affineProduct (A ∘ Fin.succ) (tail n x) +
      x 0*affineProduct (A ∘ Fin.succ) (tail n x)
    simp only [affineProduct,Fin.prod_univ_succ,Function.comp_apply,tail,AddMonoidHom.coe_mk,
      ZeroHom.coe_mk,add_mul]

private theorem derivative_basis_zero {n : Nat} (A : Fin (n+1) → Bit) :
    d ((Pi.basisFun Bit (Fin (n+1))) 0) (affineProduct A) =
      fun x => affineProduct (A ∘ Fin.succ) (tail n x) := by
  classical
  funext x
  have hb (j : Fin (n+1)) : Pi.basisFun Bit (Fin (n+1)) 0 j = if j=0 then 1 else 0 := by
    rw [Pi.basisFun_apply,Pi.single_apply]
  have hs (j : Fin n) : (x + Pi.basisFun Bit (Fin (n+1)) 0) j.succ=x j.succ := by
    simp only [Pi.add_apply,hb,Fin.succ_ne_zero,ite_false,add_zero]
  unfold d
  simp only [affineProduct,Fin.prod_univ_succ,Function.comp_apply,tail,AddMonoidHom.coe_mk,
    ZeroHom.coe_mk,Pi.add_apply,hb,ite_true,Fin.succ_ne_zero,ite_false,add_zero]
  rw [← add_mul]
  have h (a b : Bit) : a+(b+1)+(a+b)=1 := by revert a b; decide
  rw [h,one_mul]

theorem affineProduct_basis (n : Nat) (A : Fin n → Bit) :
    iter (List.ofFn (Pi.basisFun Bit (Fin n))) (affineProduct A) 0=1 := by
  classical
  induction n with
  | zero => simp [iter,affineProduct]
  | succ n ih =>
    rw [List.ofFn_succ,iter,← iter_comm,derivative_basis_zero]
    have H := congrFun (iter_pull (List.ofFn ((Pi.basisFun Bit (Fin (n+1))) ∘ Fin.succ))
      (affineProduct (A ∘ Fin.succ)) (tail n) 0) 0
    simp only [zero_add,map_zero] at H
    change iter (List.ofFn ((Pi.basisFun Bit (Fin (n+1))) ∘ Fin.succ)) _ 0 = _
    rw [H,List.map_ofFn]
    have he : tail n ∘ (Pi.basisFun Bit (Fin (n+1)) ∘ Fin.succ) =
        Pi.basisFun Bit (Fin n) := by
      funext i j
      change Pi.basisFun Bit (Fin (n+1)) i.succ j.succ = Pi.basisFun Bit (Fin n) i j
      simp only [Pi.basisFun_apply,Pi.single_apply,Fin.succ_inj]
    rw [he,ih]

omit [Module Bit T] in
/-- In every degree, the top differences of a product of affine factors
are the determinant of their array of linear parts. -/
theorem product_top {n : Nat} (A : Fin n → Bit)
    (L : T →+ (Fin n → Bit)) (v : Fin n → T) :
    iter (List.ofFn v) (fun x => affineProduct A (L x)) 0 =
      (Matrix.of (fun i => L (v i))).det := by
  have h := congrFun (iter_pull (List.ofFn v) (affineProduct A) L 0) 0
  simp only [zero_add,map_zero,List.map_ofFn] at h
  rw [h]
  let Q := alt (affineProduct A) (affineProduct_degree n A)
  have H := Q.eq_smul_basis_det (Pi.basisFun Bit (Fin n))
  have hQ : Q (Pi.basisFun Bit (Fin n))=1 := affineProduct_basis n A
  rw [hQ,one_smul] at H
  exact (congrArg (fun K : (Fin n → Bit) [⋀^Fin n]→ₗ[Bit] Bit => K (L ∘ v)) H).trans
    (Pi.basisFun_det_apply (L ∘ v))

#print axioms product_top
end Zaremsky.LeadingForms
