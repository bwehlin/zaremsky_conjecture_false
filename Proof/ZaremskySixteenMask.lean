import ZaremskyStrongSquare
import ZaremskyQuinticMask

namespace Zaremsky.StrongSquare
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.PolarCoordinates Zaremsky.PolarPhase Zaremsky.WeightedBent
open Zaremsky.ResidualSamples Zaremsky.WalshNorm

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
noncomputable section

@[irreducible] def counts (F : Word → Int) (a : Label) : Nat := (walsh F a.val/1024).toNat

theorem counts_cast (F : Word → Int) (hpos : ∀ x∈labels,0≤walsh F x) (a : Label) :
    (counts F a:Int)=walsh F a.val/1024 := by
  unfold counts
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (hpos _ a.property) (by decide))]



private theorem parity_sum {A : Type*} [Fintype A] (n : A → Nat) (p : A → Prop)
    [DecidablePred p] (h : ∀ a, p a ↔ n a%2=1) :
    (Finset.univ.filter p).card = ∑ a, n a%2 := by
  have he (a : A) : n a%2 = if p a then 1 else 0 := by
    by_cases ha : p a
    · rw [ite_eq_left ha]; exact (h a).mp ha
    · rw [ite_eq_right ha]
      have hh : n a%2≠1 := fun he => ha ((h a).mpr he)
      omega
  simp only [he,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

private theorem halves {A : Type*} [Fintype A] (n : A → Nat) :
    (∑ a,n a%2)+2*(∑ a,n a/2) = ∑ a,n a := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => by omega)

/-- A genuine denominator-sixteen odd mask must be strictly below twice
the minimum weight. This is the exact high-weight half of its exclusion. -/
theorem denominator_sixteen_mask_small (F : Word → Int)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (hpos : ∀ x∈labels,0≤walsh F x) (hdiv : ∀ x∈labels,walsh F x%1024=0) :
    (Finset.univ.filter (fun a : Label => (walsh F a.val/1024)%2=1)).card < 64 := by
  classical
  let n := counts F
  have hnInt (a : Label) : (n a:Int)=walsh F a.val/1024 := counts_cast F hpos a
  have hW (a : Label) : walsh F a.val=1024*(n a:Int) := by
    have h := hdiv _ a.property
    rw [hnInt]
    omega
  have hsum : (∑ a : Label, walsh F a.val) = 98304 := by
    rw [sum_labels (walsh F)]
    change S labels (walsh F) = _
    rw [total_raw_mass_diagonal]
    change 16384*F FlatRemoval.origin=_
    rw [h0]
    decide
  have hn : (∑ a,n a)=96 := by
    simp only [hW,← Finset.mul_sum] at hsum
    have h : (∑ a, (n a:Int))=96 := by omega
    exact_mod_cast h
  have hOdd : (Finset.univ.filter (fun a : Label => (walsh F a.val/1024)%2=1)).card =
      ∑ a, n a%2 :=
    parity_sum n _ (fun a => by
      have h := hnInt a
      omega)
  have hsum' := (halves n).trans hn
  by_cases he : (∑ a,n a%2)<64
  · rw [hOdd]
    exact he
  · exact (sixteen_high_weight_impossible F n h0 hpar hcap hpos hn (by omega) hW).elim


/-- If the normalized denominator is genuinely 16, the degree-nine
odd mask has weight at least 32 and strictly less than 64. -/
theorem candidate_sixteen (F : Word → Int)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (hpos : ∀ x∈labels,0≤walsh F x) (hdiv : ∀ x∈labels,walsh F x%1024=0) :
    (∀ x∈labels,walsh F x%2048=0) ∨
      (CubicSlices.degree 9 (fun v : V => ((walsh F (encode v).val / 1024 : Int):Bit)) ∧
      32 ≤ (Finset.univ.filter (fun a : Label => (walsh F a.val/1024)%2=1)).card ∧
      (Finset.univ.filter (fun a : Label => (walsh F a.val/1024)%2=1)).card <64) := by
  let b (a : Word) := walsh F a / 1024
  have hscale (a : Word) (ha : a ∈ labels) : walsh F a=1024*b a := by
    have h := hdiv a ha
    dsimp only [b]
    omega
  by_cases hodd : ∃ a ∈ labels, b a%2=1
  · right
    refine ⟨TriangularDegree.denominator_degree 4 (by decide) (by decide) F b hpar hscale,?_,
      denominator_sixteen_mask_small F h0 hpar hcap hpos hdiv⟩
    change 32 ≤ (Finset.univ.filter (fun a : Label => b a.val%2=1)).card
    rw [DenominatorEleven.filter_count b]
    exact Fourier.denominator_minweight 4 (by decide) (by decide) F b hpar hscale hodd
  · left
    intro a ha
    have h : b a%2≠1 := fun h => hodd ⟨a,ha,h⟩
    rw [hscale a ha]
    omega

#print axioms denominator_sixteen_mask_small
#print axioms candidate_sixteen
end
end Zaremsky.StrongSquare
