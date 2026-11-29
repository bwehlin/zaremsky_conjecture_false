import ZaremskySubdivisionChains
import Mathlib.Logic.Relation

namespace Zaremsky.Simplicial.FiniteSupport

variable {U V W : Type} {K : Complex U} {L : Complex V} {M : Complex W}

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T

def Map.comp (g : Map L M) (f : Map K L) : Map K M where
  toFun := g.toFun ∘ f.toFun
  face s _ hs := by
    rw [← Finset.image_image]
    exact g.face _ (f.face _ hs)

theorem push_comp (g : Map L M) (f : Map K L) (n : Nat) :
    push (g.comp f) n = (push g n).comp (push f n) := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  ext b
  rw [AddMonoidHom.comp_apply]
  let S := a.val.image f.toFun
  have hI : a.val.image (g.comp f).toFun = S.image g.toFun :=
    by change a.val.image (g.toFun ∘ f.toFun) = (a.val.image f.toFun).image g.toFun; rw [Finset.image_image]
  by_cases h : S.card = n
  · let e : L.Face n := ⟨S, f.face _ a.property.1,h⟩
    have hh : push f n (Finsupp.single a c) = Finsupp.single e c := by
      ext r
      rw [push_single,Finsupp.single_apply]
      have hr : a.val.image f.toFun = r.val ↔ e=r := ⟨fun H => Subtype.ext H,congrArg Subtype.val⟩
      simp [hr]
    rw [hh,push_single,push_single,hI]
  · have hh : push f n (Finsupp.single a c) = 0 := by
      ext r
      rw [push_single,Finsupp.zero_apply,if_neg]
      intro H
      apply h
      change (a.val.image f.toFun).card = n
      exact H.symm ▸ r.property.2
    rw [hh,map_zero,Finsupp.zero_apply,push_single,hI,if_neg]
    intro H
    have hle : S.card ≤ n := Finset.card_image_le.trans_eq a.property.2
    have hge : n ≤ S.card := by rw [← b.property.2,← H]; exact Finset.card_image_le
    exact h (le_antisymm hle hge)

def constantMap (v : V) (hv : L.face {v}) : Map K L :=
  ⟨fun _ => v, fun s _ _ => L.down hv (by
    intro w hw
    obtain ⟨_,_,he⟩ := Finset.mem_image.mp hw
    simp [← he])⟩

theorem constant_bounds (v : V) (hv : L.face {v}) (x : Chain K n) (hx : Cycle x) :
    ∃ y : Chain L (n+1), d L n y = push (constantMap v hv) n x := by
  have hs : Supported {v} (push (constantMap v hv) n x) := by
    rw [← extend_identity (push (constantMap v hv) n)]
    apply extend_support
    intro a _ b hb
    rw [basis,push_single] at hb
    by_cases he : a.val.image (constantMap (K:=K) v hv).toFun = b.val
    · rw [← he]
      intro t ht
      obtain ⟨_,_,hhh⟩ := Finset.mem_image.mp ht
      simp [← hhh,constantMap]
    · simp [he] at hb
  obtain ⟨y,_,hy⟩ := fill_supported {v} hv v (by simp) _ hs (push_cycle _ x hx)
  exact ⟨y,hy⟩

theorem contiguity_path_homologous (f g : Map K L)
    (h : Relation.ReflTransGen Contiguous f g) (x : Chain K n) (hx : Cycle x) :
    ∃ y : Chain L (n+1), d L n y = push f n x + push g n x := by
  induction h with
  | refl => exact ⟨0,by simp [add_self_chain]⟩
  | @tail b c hab hbc ih =>
    obtain ⟨y,hy⟩ := ih
    obtain ⟨z,hz⟩ := contiguous_homologous b c hbc x hx
    refine ⟨y+z,?_⟩
    rw [map_add,hy,hz,add_assoc,← add_assoc (push b n x),add_self_chain,zero_add]

theorem contiguity_path_bounds (f : Map K L) (v : V) (hv : L.face {v})
    (h : Relation.ReflTransGen Contiguous f (constantMap v hv))
    (x : Chain K n) (hx : Cycle x) :
    ∃ y : Chain L (n+1), d L n y = push f n x := by
  obtain ⟨y,hy⟩ := contiguity_path_homologous f _ h x hx
  obtain ⟨z,hz⟩ := constant_bounds v hv x hx
  exact ⟨y+z,by rw [map_add,hy,hz,add_assoc,add_self_chain,add_zero]⟩

/-- Bounding after the collapse implies bounding before collapse. -/
theorem collapse_reflects_boundary {T : Type} (C : Complex T) [Finite T]
    (x : Chain (subdivision C) n) (hx : Cycle x)
    (h : ∃ y, d C n y = push (collapseMap C) n x) :
    ∃ y, d (subdivision C) n y = x := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨z,hz⟩ := sdHom_composite C x hx
  refine ⟨z + (subdivide C).app (n+1) y,?_⟩
  rw [map_add,hz,← (subdivide C).comm_apply,hy,add_comm _ x,add_assoc,add_self_chain,add_zero]

structure FiniteComplex where
  V : Type
  K : Complex V
  finite : Finite V

instance (S : FiniteComplex) : Finite S.V := S.finite

def FiniteComplex.iter (S : FiniteComplex) : Nat → FiniteComplex
  | 0 => S
  | k+1 =>
    let C := S.iter k
    ⟨NonemptyFace C.K,subdivision C.K,Finite.of_fintype _⟩

def iterCollapse (S : FiniteComplex) : (k : Nat) → Map (S.iter k).K S.K
  | 0 => identityMap S.K
  | k+1 => (iterCollapse S k).comp (collapseMap (S.iter k).K)

theorem iterCollapse_reflects (S : FiniteComplex) (k : Nat) (n : Nat)
    (x : Chain (S.iter k).K n) (hx : Cycle x)
    (h : ∃ y, d S.K n y = push (iterCollapse S k) n x) :
    ∃ y, d (S.iter k).K n y = x := by
  induction k with
  | zero =>
    change ∃ y, d S.K n y = push (identityMap S.K) n x at h
    simp only [push_identity, AddMonoidHom.id_apply, id] at h
    exact h
  | succ k ih =>
    change ∃ y, d (subdivision (S.iter k).K) n y = x
    apply collapse_reflects_boundary (S.iter k).K x hx
    apply ih _ (push_cycle _ x hx)
    change ∃ y, d S.K n y = push ((iterCollapse S k).comp (collapseMap (S.iter k).K)) n x at h
    simp only [push_comp,AddMonoidHom.comp_apply] at h
    exact h

theorem iter_original_acyclic (S : FiniteComplex) (k : Nat) (h : Acyclic (S.iter k).K) :
    Acyclic S.K := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (original_acyclic _ h)

/-- The purely simplicial part of the finite contraction argument. -/
theorem acyclic_of_iterated_contiguity (S : FiniteComplex) (k : Nat) (v : S.V) (hv : S.K.face {v})
    (h : Relation.ReflTransGen Contiguous (iterCollapse S k) (constantMap v hv)) :
    Acyclic S.K := by
  apply iter_original_acyclic S k
  intro n x hx
  exact iterCollapse_reflects S k n x hx (contiguity_path_bounds _ v hv h x hx)

#print axioms acyclic_of_iterated_contiguity
end
end Zaremsky.Simplicial.FiniteSupport
