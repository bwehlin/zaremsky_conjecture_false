import ZaremskyQuarterClassification
import ZaremskyPhysicalSubsets
import ZaremskyStrongSquare

namespace Zaremsky.QuarterSamples
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.PolarCoordinates Zaremsky.PolarPhysical
open Zaremsky.RecoveryCandidate Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuarterTrade Zaremsky.PhysicalSubsets Zaremsky.QuarterArray

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Quarter masses can be represented by exactly 24 rows, including repetitions. -/
theorem quarter_samples (F : Word → Int) (h0 : F FlatRemoval.origin=6)
    (d : V → Nat) (hd : ∀ x, coeff F x=(d x:ℚ)/4) :
    ∃ a : Row → V, ∀ S : Finset Index,
      (∑ r, ∏ i ∈ S, phase (physicalBit (a r) i)) = 4*F (encode (argument S)).val := by
  classical
  have hm := StrongSquare.coeff_mass F h0
  have H : (∑ x : V,d x)=24 := by
    have h : (((∑ x : V,d x):Nat):ℚ)=24 := by
      have h : (∑ x : V,(d x:ℚ)/4)=6 := by simpa only [hd] using hm
      simp only [div_eq_mul_inv,←Finset.sum_mul] at h
      rw [Nat.cast_sum]
      linarith only [h]
    exact_mod_cast h
  let R := Σ x : V, Fin (d x)
  have hR : Fintype.card R=24 := by rw [Fintype.card_sigma]; simpa only [Fintype.card_fin] using H
  let e : Row ≃ R := (Fintype.equivFinOfCardEq hR).symm
  refine ⟨fun r => (e r).1,?_⟩
  intro S
  let f (v : V) := ∏ i ∈ S, phase (physicalBit v i)
  have hs : (∑ r, f (e r).1)=∑ v : V, (d v:Int)*f v := by
    calc
      _ = ∑ p : R, f p.1 := Fintype.sum_equiv e _ (fun p : R => f p.1) (fun _ => rfl)
      _ = _ := by rw [Fintype.sum_sigma]; simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (∑ r, f (e r).1)=_
  rw [hs]
  have hv := spectral_transform F (argument S)
  unfold WeightedBent.transform at hv
  simp only [hd,pair_arg,←Int.cast_prod] at hv
  have he : (∑ v : V, ((d v:Int)*f v:ℤ):ℚ)=4*(F (encode (argument S)).val:ℚ) := by
    simp only [Int.cast_mul,Int.cast_natCast]
    have h (v : V) : (d v:ℚ)*(f v:ℚ)=4*(((d v:ℚ)/4)*(f v:ℚ)) := by ring
    simp only [h,←Finset.mul_sum]
    change 4*(∑ v : V,(d v:ℚ)/4*(f v:ℚ))=_
    rw [show (∑ v : V,(d v:ℚ)/4*(f v:ℚ))=(F (encode (argument S)).val:ℚ) from hv]
  exact_mod_cast he

private theorem first_sign (F : Word→Int)
    (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (i : Index) : F (generator i)=1 ∨ F (generator i)= -1 := by
  have hp := hpar _ (generator_mem i)
  have hc := hcap _ (generator_mem i)
  rw [w_generator] at hp hc
  norm_num at hp hc
  omega

private theorem prod_even_phases (v : V) : (∏ i : Index,phase (physicalBit v i))=1 := by
  have hs : (∑ i : Index,physicalBit v i)=0 := by
    rw [Fintype.sum_option]
    simp only [physicalBit,CubicNormalForm.binary_add_self]
  have h (S : Finset Index) : (∏ i ∈ S,phase (physicalBit v i)) =
      phase (∑ i ∈ S,physicalBit v i) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [phase]
    | insert i S hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi,phase_add,ih]
  rw [h,hs]
  decide

private theorem pair_set_card {I : Type*} [DecidableEq I] {i j : I} (hij : i≠j) :
    ({i,j}:Finset I).card=2 := by simp [Finset.card_insert_of_notMem,hij]

private theorem triple_set_card {I : Type*} [DecidableEq I] {i j k : I}
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ({i,j,k}:Finset I).card=3 := by simp [Finset.card_insert_of_notMem,hij,hik,hjk]

private theorem five_set_card {I : Type*} [DecidableEq I] {i j k l m : I}
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (him : i≠m) (hjk : j≠k) (hjl : j≠l) (hjm : j≠m)
    (hkl : k≠l) (hkm : k≠m) (hlm : l≠m) :
    ({i,j,k,l,m}:Finset I).card=5 := by
  simp [Finset.card_insert_of_notMem,hij,hik,hil,him,hjk,hjl,hjm,hkl,hkm,hlm]

/-- In normalized signs, the spectral row products are the original
Fourier values multiplied by the product of the first-moment signs. -/
theorem quarter_law (F : Word → Int)
    (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (a : Row → V) (ha : ∀ S : Finset Index,
      (∑ r, ∏ i ∈ S, phase (physicalBit (a r) i))=4*F (encode (argument S)).val) :
    ∃ L : Law, L.FifthBound ∧ ∃ e : Col ≃ Index, ∀ S : Finset Col,
      (∑ r, ∏ i ∈ S,L.y r i) =
        4*(∏ i ∈ S,F (generator (e i)))*F (encode (argument (S.map e.toEmbedding))).val := by
  classical
  let e : Col ≃ Index := Fintype.equivOfCardEq (by decide)
  let d (i : Col) := F (generator (e i))
  let x (r : Row) (i : Col) := phase (physicalBit (a r) (e i))
  let y (r : Row) (i : Col) := d i*x r i
  have hd (i : Col) : d i=1 ∨ d i= -1 := first_sign F hpar hcap (e i)
  have hx (r : Row) (i : Col) : x r i=1 ∨ x r i= -1 := phase_sign _
  have hy (r : Row) (i : Col) : y r i=1 ∨ y r i= -1 := by
    rcases hd i with h|h <;> rcases hx r i with h'|h' <;> simp [y,h,h']
  have hprod (r : Row) : (∏ i, y r i)=∏ i,d i := by
    simp only [y,Finset.prod_mul_distrib]
    have he : (∏ i,x r i)=1 := by
      unfold x
      rw [Fintype.prod_equiv e _ (fun i => phase (physicalBit (a r) i)) (fun _=> rfl)]
      exact prod_even_phases (a r)
    rw [he,mul_one]
  have hm (S : Finset Col) : (∑ r, ∏ i ∈ S,y r i) =
      4*(∏ i ∈ S,d i)*F (encode (argument (S.map e.toEmbedding))).val := by
    simp only [y,Finset.prod_mul_distrib,←Finset.mul_sum]
    have he := ha (S.map e.toEmbedding)
    rw [show (∑ r, ∏ i ∈ S,x r i) =
        ∑ r, ∏ i ∈ S.map e.toEmbedding,phase (physicalBit (a r) i) by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.prod_map]
      rfl,he]
    ring
  have hm1 (i : Col) : (∑ r,y r i)=4 := by
    have hh := hm {i}
    have he : argument (({i}:Finset Col).map e.toEmbedding)=gen (e i) := by
      simp only [Finset.map_singleton,argument,Finset.sum_singleton,Equiv.toEmbedding_apply]
    rw [he,encode_gen] at hh
    simp only [Finset.prod_singleton] at hh
    change (∑ r,y r i)=4*d i*d i at hh
    rcases hd i with h|h <;> simpa only [h,mul_one,mul_neg_one,neg_neg] using hh
  have hbound (S : Finset Col) (hW : w (encode (argument (S.map e.toEmbedding))).val=0) :
      (∑ r, ∏ i ∈ S,y r i)=0 := by
    rw [hm S]
    have hc := hcap _ (encode (argument (S.map e.toEmbedding))).property
    rw [hW] at hc
    have hz : F (encode (argument (S.map e.toEmbedding))).val=0 := by omega
    rw [hz,mul_zero]
  have hm3 (i j k : Col) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      (∑ r,y r i*y r j*y r k)=0 := by
    have he := hbound {i,j,k} (by
      rw [w_arg,Finset.card_map,triple_set_card hij hik hjk]
      decide)
    rw [show (∑ r, ∏ z ∈ ({i,j,k}:Finset Col), y r z)=(∑ r,y r i*y r j*y r k) by
      apply Finset.sum_congr rfl
      intro r _
      simp [Finset.prod_insert,hij,hik,hjk,mul_assoc]] at he
    exact he
  have hmult (S : Finset Col) : (∏ i ∈ S,d i)=1 ∨ (∏ i ∈ S,d i)= -1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.prod_insert hi]; rcases hd i with h|h <;>
        rcases ih with h'|h' <;> simp [h,h']
  have hm2 (i j : Col) (hij : i≠j) : ∃ q : Int,-5≤q ∧ q≤5 ∧ q%2=1 ∧ (∑ r,y r i*y r j)=4*q := by
    let S : Finset Col := {i,j}
    let u := (encode (argument (S.map e.toEmbedding))).val
    have hW : w u=5 := by
      change w (encode (argument (S.map e.toEmbedding))).val=5
      rw [w_arg,Finset.card_map,show S.card=2 from pair_set_card hij]
      decide
    have hU := (encode (argument (S.map e.toEmbedding))).property
    have hc := hcap _ hU
    have hp := hpar _ hU
    change -max (w u) (-w u)≤F u ∧ F u≤max (w u) (-w u) at hc
    change F u%2=w u%2 at hp
    rw [hW] at hc hp
    have hh := hm S
    unfold S at hh
    rw [show (∑ r, ∏ z ∈ ({i,j}:Finset Col),y r z)=(∑ r,y r i*y r j) by
      apply Finset.sum_congr rfl
      intro r _
      simp [Finset.prod_insert,hij]] at hh
    change (∑ r,y r i*y r j)=4*(∏ z ∈ S,d z)*F u at hh
    rcases hmult S with h|h
    · rw [h] at hh
      refine ⟨F u,?_,?_,?_,?_⟩ <;> omega
    · rw [h] at hh
      refine ⟨-F u,?_,?_,?_,?_⟩ <;> omega
  let L : Law := ⟨y,hy,∏ i,d i,hprod,hm1,hm3,hm2⟩
  refine ⟨L,?_,e,hm⟩
  intro i j k l m hij hik hil him hjk hjl hjm hkl hkm hlm
  let S : Finset Col := {i,j,k,l,m}
  let u := (encode (argument (S.map e.toEmbedding))).val
  have hW : w u=1 := by
    change w (encode (argument (S.map e.toEmbedding))).val=1
    rw [w_arg,Finset.card_map,show S.card=5 from five_set_card hij hik hil him hjk hjl hjm hkl hkm hlm]
    decide
  have hc := hcap _ (encode (argument (S.map e.toEmbedding))).property
  change -max (w u) (-w u)≤F u ∧ F u≤max (w u) (-w u) at hc
  rw [hW] at hc
  have hh := hm S
  unfold S at hh
  rw [show (∑ r, ∏ z ∈ ({i,j,k,l,m}:Finset Col),y r z)=
      (∑ r,y r i*y r j*y r k*y r l*y r m) by
    apply Finset.sum_congr rfl
    intro r _
    simp [Finset.prod_insert,hij,hik,hil,him,hjk,hjl,hjm,hkl,hkm,hlm,mul_assoc]] at hh
  change (∑ r,y r i*y r j*y r k*y r l*y r m)=4*(∏ z ∈ S,d z)*F u at hh
  rcases hmult S with h|h <;> change (∑ r,y r i*y r j*y r k*y r l*y r m).natAbs≤4 <;>
    rw [hh,h] <;> omega

#print axioms quarter_samples
#print axioms quarter_law
end Zaremsky.QuarterSamples
