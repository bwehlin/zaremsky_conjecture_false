import ZaremskyShortTradeMoments

namespace Zaremsky.ShortTrade
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.VolumeForms
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Every affine three-flat in a coordinate cube has three genuine
coordinate pivots. No change to the tests in the original trade is needed. -/
theorem three_pivots (H : Submodule Bit (Cube n)) (hH : Nat.card H=8) :
    ∃ i : Fin 3 → Fin n, Function.Bijective (fun x : H => fun k => x.val (i k)) := by
  classical
  letI : Fintype H := Fintype.ofFinite _
  let c (i : Fin n) : Dual H := (LinearMap.proj i).comp H.subtype
  have hs : Submodule.span Bit (Set.range c)=⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! H0
    apply hx
    ext i
    exact H0 (c i) ⟨i,rfl⟩
  let B := Module.Basis.ofSpan hs.ge
  letI : Finite (Dual H) := Finite.of_injective (fun a : Dual H => (a : H → Bit))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let I := (LinearIndepOn.extend (linearIndepOn_empty Bit id) (Set.empty_subset (Set.range c)))
  letI : Fintype I :=
    Fintype.ofFinite _
  have hdim : Module.finrank Bit H = 3 := by
    have hc := Module.card_eq_pow_finrank (K:=Bit) (V:=H)
    rw [ZMod.card,← Nat.card_eq_fintype_card,hH] at hc
    apply (pow_right_injective₀ (by decide : (0:Nat)<2) (by decide : (2:Nat)≠1))
    exact hc.symm
  have hbcard : Fintype.card I = 3 := by
    rw [← Module.finrank_eq_card_basis B,Subspace.dual_finrank_eq,hdim]
  let e : I ≃ Fin 3 := Fintype.equivFinOfCardEq hbcard
  let E := B.reindex e
  have hrange (k : Fin 3) : E k ∈ Set.range c := by
    apply Module.Basis.ofSpan_subset hs.ge
    exact ⟨e.symm k,by change B (e.symm k) = (B.reindex e) k; rw [Module.Basis.reindex_apply]⟩
  choose i hi using hrange
  have hInj : Function.Injective (fun x : H => fun k => x.val (i k)) := by
    intro x y h
    apply Classical.byContradiction
    intro hn
    obtain ⟨a,ha⟩ := sep (sub_ne_zero.mpr hn)
    have hs : ∀ k : Fin 3, E k (x-y)=0 := by
      intro k
      rw [← hi k,map_sub]
      exact sub_eq_zero.mpr (congrFun h k)
    let ev : Dual H →ₗ[Bit] Bit := Module.Dual.eval Bit H (x-y)
    have he : ev=0 := by
      apply E.ext
      exact hs
    have hh := LinearMap.congr_fun he a
    change a (x-y)=0 at hh
    rw [ha] at hh
    exact one_ne_zero hh
  refine ⟨i,hInj,?_⟩
  apply (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hInj,?_⟩ |>.2
  rw [← Nat.card_eq_fintype_card,hH,Fintype.card_pi_const,ZMod.card]
  decide

#print axioms three_pivots
end
end Zaremsky.ShortTrade
