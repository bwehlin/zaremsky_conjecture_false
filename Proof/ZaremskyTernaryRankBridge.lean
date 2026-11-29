import ZaremskyTernaryBlocks

namespace Zaremsky.TernaryRankBridge
open Zaremsky.AffineBaseline Zaremsky.RecoveryCandidate
open Zaremsky.TernaryModel Zaremsky.TernaryBlocks
open Zaremsky.TernaryGramRank (columns gram nullity)
set_option maxHeartbeats 1600000
open scoped BigOperators

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

abbrev fullKer (M : Model G R) := LinearMap.ker (columns M.Y)

private def zeroExtend (i : Index) : (Off i→T)→ₗ[T] (Index→T) where
  toFun l j := if h : j≠i then l ⟨j,h⟩ else 0
  map_add' l l' := by
    funext j
    change (if h : j≠i then (l+l') ⟨j,h⟩ else 0)=_
    by_cases h : j=i <;> simp [h]
  map_smul' c l := by
    funext j
    change (if h : j≠i then (c • l) ⟨j,h⟩ else 0)=_
    by_cases h : j=i <;> simp [h]

private theorem extension (M : Model G R) (i : Index) (l : Off i→T) :
    columns M.Y (zeroExtend i l)=columns (offY M i) l := by
  classical
  funext r
  have h0 : zeroExtend i l i=0 := by simp [zeroExtend]
  change (∑ j,M.Y r j*zeroExtend i l j)=∑ j : Off i,offY M i r j*l j
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),h0,mul_zero,add_zero]
  rw [Finset.sum_subtype (Finset.univ.erase i) (p:=fun j=>j≠i) (fun j=>by simp)]
  apply Finset.sum_congr rfl
  intro j _
  simp [offY,zeroExtend,j.property]

/-- A deleted-column dependency is a full dependency with one coefficient zero. -/
theorem lift_nullity (M : Model G R) (i : Index) :
    Module.finrank T ↥(LinearMap.ker (columns (offY M i))) ≤
      Module.finrank T ↥(fullKer M) := by
  let S := LinearMap.ker (columns (offY M i))
  let W := fullKer M
  let L : S→ₗ[T] W := {
    toFun := fun l=>⟨zeroExtend i l.val,LinearMap.mem_ker.mpr (by rw [extension]; exact LinearMap.mem_ker.mp l.property)⟩
    map_add' := fun l l'=>Subtype.ext (map_add (zeroExtend i) l.val l'.val)
    map_smul' := fun c l=>Subtype.ext (map_smul (zeroExtend i) c l.val) }
  apply LinearMap.finrank_le_finrank_of_injective (f:=L)
  intro l l' h
  apply Subtype.ext
  funext j
  have H := congrArg (fun x : W=>x.val j.val) h
  change zeroExtend i l.val j.val=zeroExtend i l'.val j.val at H
  simpa [zeroExtend,j.property] using H

theorem singular_bound {K : Type*} [Fintype K]
    (M : Model G R) (i : Index) (hi : M.v i≠0) (a : K→G)
    (hInj : Function.Injective a)
    (hDis : ∀ k l,a k≠a l+M.v i)
    (hAt : ∀ k,∃ j : Off i,M.v j.val=a k)
    (hS : ∀ k,(size M i (a k):T)*(size M i (a k+M.v i):T)=1) :
    Fintype.card K≤2+2*Module.finrank T ↥(fullKer M) := by
  classical
  have H := blocks_nullity M i hi a hInj hDis hAt hS
  have hn := lift_nullity M i
  have hw (r : R) : offW M i r≠0 := by
    intro h
    have e := M.ysq r i
    change M.Y r i=0 at h
    rw [h,zero_mul] at e
    exact zero_ne_one e
  have h := nullity (offY M i) (offW M i) hw
  have e : Fintype.card (Off i)=14 := by
    change Fintype.card {j : Index // j≠i}=14
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq i]
    decide
  change Module.finrank T ↥(LinearMap.ker (gram (offY M i) (offW M i))) + Fintype.card (Off i) ≤ Fintype.card R + 2*Module.finrank T ↥(LinearMap.ker (columns (offY M i))) at h
  rw [e,M.countR] at h
  omega

theorem kernel_eqs (M : Model G R) (l : fullKer M) :
    Contraction.PairEquations M.v M.t l.val :=
  equations M l.val (congrFun (LinearMap.mem_ker.mp l.property))

/-- A single coordinate determining every kernel element bounds the nullity by one. -/
theorem nullity_le_one (M : Model G R) (i : Index)
    (h : ∀ l : fullKer M,l.val i=0→l.val=0) :
    Module.finrank T ↥(fullKer M)≤1 := by
  let E : ↥(fullKer M)→ₗ[T] T := (LinearMap.proj i).comp (fullKer M).subtype
  have he : Function.Injective E := by
    apply (LinearMap.ker_eq_bot.mp _)
    rw [Submodule.eq_bot_iff]
    intro l hl
    apply Subtype.ext
    exact h l (LinearMap.mem_ker.mp hl)
  simpa using LinearMap.finrank_le_finrank_of_injective (f:=E) he

theorem nullity_zero (M : Model G R)
    (h : ∀ l : fullKer M,l.val=0) :
    Module.finrank T ↥(fullKer M)=0 := by
  have hS : fullKer M=⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun l hl=>h ⟨l,hl⟩
  rw [hS,finrank_bot]

#print axioms singular_bound
#print axioms nullity_le_one
#print axioms nullity_zero
end Zaremsky.TernaryRankBridge
