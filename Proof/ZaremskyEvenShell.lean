import ZaremskyActiveSupport

namespace Zaremsky.EvenShell
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.ActiveSupport Zaremsky.QuadraticWeight

variable {U I J : Type*}
  [AddCommGroup U] [Module Bit U] [Fintype U] [Fintype I] [Fintype J]

def sumBit (I : Type*) [Fintype I] : (I→Bit)→ₗ[Bit] Bit :=
  EighthAnnihilator.binary_charge I

private theorem sum_on_active (f : U→ₗ[Bit] (I→Bit)) (u : U) :
    (∑ i : {i // i∈active f.toAddMonoidHom}, f u i.val)=∑ i : I,f u i := by
  classical
  rw [←Finset.sum_subtype (active f.toAddMonoidHom) (fun _=>Iff.rfl)]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  have H : f u x≠1 := fun hh=>hx ((mem_active _ _).mpr ⟨u,hh⟩)
  exact (by decide : ∀ b : Bit,b≠1 → b=0) _ H

def restrictActive (f : U→ₗ[Bit] (I→Bit)) :
    U→ₗ[Bit] ({i // i∈active f.toAddMonoidHom}→Bit) where
  toFun u i := f u i.val
  map_add' u v := by funext i; simp
  map_smul' b u := by funext i; simp

theorem restricted_inj (f : U→ₗ[Bit] (I→Bit)) (hi : Function.Injective f) :
    Function.Injective (restrictActive f) := by
  intro x y h
  apply hi
  funext i
  by_cases hh : i∈active f.toAddMonoidHom
  · exact congrFun h ⟨i,hh⟩
  · have H (z : U) : f z i=0 := (by decide : ∀ b : Bit,b≠1 → b=0) _
      (fun h=>hh ((mem_active _ _).mpr ⟨z,h⟩))
    rw [H,H]

def evenLift (f : U→ₗ[Bit] (I→Bit)) (he : ∀ u, (∑ i,f u i)=0) :
    U→ₗ[Bit] ↥(LinearMap.ker (sumBit {i // i∈active f.toAddMonoidHom})) where
  toFun u := ⟨restrictActive f u, LinearMap.mem_ker.mpr ((sum_on_active f u).trans (he u))⟩
  map_add' u v := Subtype.ext ((restrictActive f).map_add u v)
  map_smul' b u := Subtype.ext ((restrictActive f).map_smul b u)

theorem evenLift_inj (f : U→ₗ[Bit] (I→Bit)) (he : ∀ u,(∑ i,f u i)=0)
    (hi : Function.Injective f) : Function.Injective (evenLift f he) :=
  fun _ _ h=>restricted_inj f hi (congrArg Subtype.val h)

theorem even_dim (K : Type*) [Fintype K] [Nonempty K] :
    Module.finrank Bit ↥(LinearMap.ker (sumBit K))+1=Fintype.card K := by
  classical
  let i : K := Classical.arbitrary K
  have hS : Function.Surjective (sumBit K) := by
    intro b
    refine ⟨Pi.single i b,?_⟩
    change (∑ j, Pi.single i b j)=b
    simp [Pi.single_apply]
  have H := LinearMap.finrank_range_add_finrank_ker (sumBit K)
  rw [LinearMap.range_eq_top.mpr hS,finrank_top,Module.finrank_self,Module.finrank_fintype_fun_eq_card] at H
  omega

/-- At the cap lower-bound equality, physical weight agrees
pointwise with residual weight and the physical active coordinates
carry exactly the whole even code. -/
theorem equality (f : U→ₗ[Bit] (I→Bit)) (g : U→ₗ[Bit] (J→Bit))
    (hf : Function.Injective f) (he : ∀ u,(∑ i,f u i)=0)
    (hw : ∀ u,weight (f u)≤weight (g u)) (hK : 2≤Fintype.card J)
    (hDim : Module.finrank Bit U+1=Fintype.card J) :
    (active f.toAddMonoidHom).card=Fintype.card J ∧
    (∀ u,weight (f u)=weight (g u)) ∧ Function.Surjective (evenLift f he) := by
  classical
  let S := {i // i∈active f.toAddMonoidHom}
  let v := evenLift f he
  have hI := evenLift_inj f he hf
  have hn : Nonempty S := by
    by_contra! h
    have hK : IsEmpty S := h
    have hall (x y : U) : x=y :=
      restricted_inj f hf (funext (fun i=>hK.elim i))
    letI : Subsingleton U := ⟨hall⟩
    have hz : Module.finrank Bit U=0 := Module.finrank_zero_of_subsingleton
    omega
  letI := hn
  have hL := LinearMap.finrank_le_finrank_of_injective (f:=v) hI
  have hS := even_dim S
  have hCard := Fintype.card_coe (active f.toAddMonoidHom)
  change Fintype.card S=(active f.toAddMonoidHom).card at hCard
  have hM := active_mono f.toAddMonoidHom g.toAddMonoidHom hw
  have hP := Finset.card_le_univ (active g.toAddMonoidHom)
  change Module.finrank Bit U≤Module.finrank Bit ↥(LinearMap.ker (sumBit S)) at hL
  have hEq : (active f.toAddMonoidHom).card=(active g.toAddMonoidHom).card := by omega
  have hC : (active f.toAddMonoidHom).card=Fintype.card J := by omega
  refine ⟨hC,weight_eq_of_active_eq _ _ hw hEq,?_⟩
  have hD : Module.finrank Bit U=Module.finrank Bit ↥(LinearMap.ker (sumBit S)) := by omega
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [LinearMap.finrank_range_of_inj hI,hD]

#print axioms equality
end Zaremsky.EvenShell
