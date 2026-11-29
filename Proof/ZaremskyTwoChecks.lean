import ZaremskyEighthCoveredGap

namespace Zaremsky.TwoChecks
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.EvenShell

variable {I : Type*} [Fintype I] [Nonempty I]

/-- A binary subspace of codimension at most two contained in the
even code is cut out by the parity check and at most one other check. -/
theorem cut (H : Submodule Bit (I→Bit))
    (he : H≤LinearMap.ker (sumBit I))
    (hd : Fintype.card I≤Module.finrank Bit H+2) :
    ∃ g : (I→Bit)→ₗ[Bit] Bit,∀ x,x∈H ↔ sumBit I x=0 ∧ g x=0 := by
  classical
  let E := LinearMap.ker (sumBit I)
  by_cases h : H=E
  · exact ⟨0,fun x=>by rw [h]; simp [E,LinearMap.mem_ker]⟩
  let H' := H.comap E.subtype
  have hProper : H'<⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro hh
    apply h
    apply le_antisymm he
    intro x hx
    have hz : (⟨x,hx⟩ : E)∈H' := by rw [hh]; exact Submodule.mem_top
    exact hz
  obtain ⟨g,hg,hZ⟩ := H'.exists_dual_map_eq_bot_of_lt_top hProper inferInstance
  have hKill : H'≤LinearMap.ker g := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    have hh : g x∈H'.map g := Submodule.mem_map_of_mem hx
    rw [hZ] at hh
    simpa using hh
  have hS : Function.Surjective g := by
    obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp hg
    have h1 : g x=1 := (by decide : ∀ z : Bit,z≠0 → z=1) _ hx
    intro b
    rcases (by decide : ∀ z : Bit,z=0 ∨ z=1) b with rfl|rfl
    · exact ⟨0,map_zero g⟩
    · exact ⟨x,h1⟩
  have hDim := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hS,finrank_top,Module.finrank_self] at hDim
  have hE := even_dim I
  change Module.finrank Bit E+1=Fintype.card I at hE
  have hH : Module.finrank Bit H'=Module.finrank Bit H :=
    (Submodule.comapSubtypeEquivOfLe he).finrank_eq
  have hh : H'=LinearMap.ker g := Submodule.eq_of_le_of_finrank_le hKill (by omega)
  obtain ⟨p,hp⟩ := E.subtype.exists_leftInverse_of_injective
    ((LinearMap.ker_eq_bot (f:=E.subtype)).mpr Subtype.val_injective)
  refine ⟨g.comp p, fun x=>?_⟩
  constructor
  · intro hx
    have he' : x∈E := he hx
    have hx' : (⟨x,he'⟩:E)∈H' := hx
    have hpx : p x=(⟨x,he'⟩:E) := DFunLike.congr_fun hp ⟨x,he'⟩
    refine ⟨he',?_⟩
    change g (p x)=0
    rw [hpx]
    exact LinearMap.mem_ker.mp (hh ▸ hx')
  · intro ⟨he',hg'⟩
    have hpx : p x=(⟨x,he'⟩:E) := DFunLike.congr_fun hp ⟨x,he'⟩
    change g (p x)=0 at hg'
    rw [hpx] at hg'
    exact (show (⟨x,he'⟩:E)∈H' from hh.symm ▸ LinearMap.mem_ker.mpr hg')

#print axioms cut
end Zaremsky.TwoChecks
