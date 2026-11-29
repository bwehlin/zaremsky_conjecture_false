import ZaremskyQuarterSamples
import ZaremskyQuadraticMaskSpectrum

namespace Zaremsky.QuarterRigidity
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.PolarCoordinates Zaremsky.TailContainer
open Zaremsky.QuarterArray Zaremsky.QuarterSamples Zaremsky.PhysicalSubsets Zaremsky.RecoveryCandidate

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem even_rows (L : Law) (hF : L.FifthBound)
    (S : Finset Col) (heven : S.card%2=0) :
    (∑ r, ∏ i ∈ S,L.y r i) = 24-2*(S.card:Int) := by
  classical
  obtain ⟨g,hginj,hg,hr⟩ := L.classify hF
  let D : Finset Row := Finset.univ.image g
  let E : Finset Row := Finset.univ \ D
  have hD : D.card=15 := by
    dsimp [D]
    rw [Finset.card_image_of_injective _ hginj,Finset.card_univ,Fintype.card_fin]
  have hE : E.card=9 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ,Fintype.card_fin,hD] at h
    exact Nat.add_right_cancel (show E.card+15=9+15 from h)
  have h₁ (i : Col) : (∏ j ∈ S,L.y (g i) j)=1-2*(if i∈S then (1:Int) else 0) := by
    by_cases hi : i∈S
    · rw [ite_eq_left hi]
      have he := Finset.prod_erase_mul S (L.y (g i)) hi
      have hz : (∏ j ∈ S.erase i,L.y (g i) j)=1 :=
        Finset.prod_eq_one (fun j hj => (hg i).2 j (Finset.mem_erase.mp hj).1)
      rw [hz,(hg i).1] at he
      omega
    · rw [ite_eq_right hi]
      have hz : (∏ j ∈ S,L.y (g i) j)=1 :=
        Finset.prod_eq_one (fun j hj => (hg i).2 j (fun he => hi (he ▸ hj)))
      rw [hz]
      decide
  have h₂ (r : Row) (hr' : r∈E) : (∏ j ∈ S,L.y r j)=1 := by
    have hh (i : Col) : r≠g i := by
      intro h
      exact (Finset.mem_sdiff.mp hr').2 (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h.symm⟩)
    rw [Finset.prod_congr rfl (fun i _ => hr r hh i),Finset.prod_const]
    have hn : S.card=2*(S.card/2) := by omega
    rw [hn,pow_mul]
    simp
  have hs := Finset.sum_sdiff (f:=fun r => ∏ j ∈ S,L.y r j) (Finset.subset_univ D)
  change (∑ r ∈ E,∏ j ∈ S,L.y r j)+(∑ r ∈ D,∏ j ∈ S,L.y r j)=_ at hs
  rw [Finset.sum_congr rfl h₂,Finset.sum_const,nsmul_eq_mul,mul_one,hE] at hs
  have h := Finset.sum_image (s:=Finset.univ) (g:=g)
    (f:=fun r => ∏ j ∈ S,L.y r j) (fun a _ b _ h => hginj h)
  change (∑ r ∈ D,∏ j ∈ S,L.y r j)=_ at h
  rw [h] at hs
  simp only [h₁,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  have hcard : (∑ i : Col, if i∈S then (1:Int) else 0)=S.card := by
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp
  rw [hcard] at hs
  omega

private theorem prod_sign (d : Col → Int) (hd : ∀ i,d i=1 ∨ d i= -1)
    (S : Finset Col) : (∏ i ∈ S,d i)=1 ∨ (∏ i ∈ S,d i)= -1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi]; rcases hd i with h|h <;>
      rcases ih with h'|h' <;> simp [h,h']

/-- The original capped Fourier lemma is fully proved for quarter-integral
spectra. In fact every original Walsh value agrees with its cap up to sign. -/
theorem original_quarter (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (d : V → Nat) (hd : ∀ x, coeff F x=(d x:ℚ)/4) :
    ∀ x∈labels,F x=w x ∨ F x= -w x := by
  classical
  obtain ⟨a,ha⟩ := quarter_samples F h0 d hd
  obtain ⟨L,hF,e,hL⟩ := quarter_law F hpar hcap a ha
  intro x hx
  obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj ⟨x,hx⟩
  have hv' : (encode v).val=x := congrArg Subtype.val hv
  obtain ⟨S,hS,harg⟩ := arg_surj v
  let T := S.map e.symm.toEmbedding
  have hTS : T.map e.toEmbedding=S := by
    ext i
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j,hj,hij⟩
      rw [Finset.mem_map] at hj
      obtain ⟨k,hk,hjk⟩ := hj
      have hh : k=i := by rw [←hij,←hjk]; simp
      rwa [←hh]
    · intro hi
      exact ⟨e.symm i,Finset.mem_map.mpr ⟨i,hi,rfl⟩,e.apply_symm_apply i⟩
  have hcard : T.card=S.card := Finset.card_map _
  have ht := hL T
  rw [even_rows L hF T (by rwa [hcard]),hTS,hcard,harg,hv'] at ht
  change (24:Int)-2*(S.card:Int) = 4*(∏ i ∈ T,F (generator (e i)))*F x at ht
  have hw := w_arg S
  rw [harg,hv',ite_eq_left hS] at hw
  change w x = 6-(S.card:Int)/2 at hw
  have hf (i : Col) : F (generator (e i))=1 ∨ F (generator (e i))= -1 := by
    have hp := hpar _ (generator_mem (e i))
    have hc := hcap _ (generator_mem (e i))
    rw [w_generator] at hp hc
    norm_num at hp hc
    omega
  rcases prod_sign _ hf T with h|h <;> rw [h] at ht <;> omega

/-- Raw Walsh divisibility by 4096 is an exact integer formulation of
quarter integrality, with no machine-integer computations. -/
theorem original_divisible (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (hpos : ∀ x∈labels,0≤walsh F x)
    (hdiv : ∀ x∈labels,walsh F x%4096=0) :
    ∀ x∈labels,F x=w x ∨ F x= -w x := by
  let n : V → Nat := fun v => (walsh F (frequency v).val/4096).toNat
  have hn (v : V) : coeff F v=(n v:ℚ)/4 := by
    let z := walsh F (frequency v).val
    have hp : 0≤z := hpos _ (frequency v).property
    have hd : z%4096=0 := hdiv _ (frequency v).property
    have he : (n v:Int)=z/4096 := Int.toNat_of_nonneg (Int.ediv_nonneg hp (by decide))
    have hq : z = 4096*(n v:Int) := by omega
    have H := congrArg (fun z : Int => (z:ℚ)) hq
    simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at H
    change (z:ℚ)/16384=(n v:ℚ)/4
    linarith only [H]
  exact original_quarter F h0 hpar hcap n hn

#print axioms original_quarter
#print axioms original_divisible
end Zaremsky.QuarterRigidity
