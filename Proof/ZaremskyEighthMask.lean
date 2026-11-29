import ZaremskyExcludeFour

namespace Zaremsky.EighthMask
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.CubicSlices Zaremsky.MaskChart Zaremsky.StrongSquare

set_option maxRecDepth 4096
noncomputable section

@[irreducible] def counts (F : Word → Int) (a : Label) : Nat := (walsh F a.val/2048).toNat

theorem counts_cast (F : Word → Int) (hpos : ∀ x∈labels,0≤walsh F x) (a : Label) :
    (counts F a:Int)=walsh F a.val/2048 := by
  unfold counts
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg (hpos _ a.property) (by decide))]

theorem counts_sum (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpos : ∀ a∈labels,0≤walsh F a) (hdiv : ∀ a∈labels,walsh F a%2048=0) :
    ∑ a : Label, counts F a=48 := by
  have hW (a : Label) : walsh F a.val=2048*(counts F a:Int) := by
    have h := hdiv _ a.property
    rw [counts_cast F hpos]
    omega
  have hsum : (∑ a : Label, walsh F a.val) = 98304 := by
    rw [sum_labels (walsh F)]
    change S labels (walsh F) = _
    rw [total_raw_mass_diagonal]
    change 16384*F FlatRemoval.origin=_
    rw [h0]
    decide
  simp only [hW,←Finset.mul_sum] at hsum
  have h : (∑ a : Label, (counts F a:Int))=48 := by omega
  exact_mod_cast h

theorem paired_mass (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpos : ∀ a∈labels,0≤walsh F a) (hdiv : ∀ a∈labels,walsh F a%2048=0) :
    weight (mask F 2048)+2*(∑ a : Label, counts F a/2)=48 := by
  have h := counts_sum F h0 hpos hdiv
  have hW : weight (mask F 2048) = ∑ a : Label, counts F a%2 := by
    rw [ExcludeSevenSix.weight_mask]
    have he (a : Label) : counts F a%2=if (walsh F a.val/2048)%2=1 then 1 else 0 := by
      have h := counts_cast F hpos a
      split <;> omega
    rw [Finset.card_filter]
    exact Finset.sum_congr rfl (fun a _=> (he a).symm)
  rw [hW,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl (fun a _=>Nat.mod_add_div (counts F a) 2)

/-- An eighth-integral law cannot use 48 distinct eighth slots. -/
theorem paired_mass_pos (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) (hdiv : ∀ a∈labels,walsh F a%2048=0) :
    0<∑ a : Label, counts F a/2 := by
  by_contra! h
  have hN (a : Label) : counts F a≤1 := by
    have H := Finset.single_le_sum (f:=fun a : Label => counts F a/2)
      (fun x _ => Nat.zero_le _) (Finset.mem_univ a)
    change counts F a/2≤(∑ x : Label,counts F x/2) at H
    omega
  have hW (a : Label) : walsh F a.val^2=4194304*(counts F a:Int) := by
    have hs := counts_cast F hpos a
    have hz := hdiv _ a.property
    have hn := hN a
    obtain ha|ha : counts F a=0 ∨ counts F a=1 := by omega
    all_goals rw [ha] at hs ⊢
    · have he : walsh F a.val=0 := by omega
      rw [he]; decide
    · have he : walsh F a.val=2048 := by omega
      rw [he]; decide
  have hc : (∑ a : Label, (counts F a:Int))=48 := by exact_mod_cast counts_sum F h0 hpos hdiv
  have hS := original_square F h0 hpar hcap hpos
  rw [coeff_square] at hS
  simp only [hW,←Finset.mul_sum,hc] at hS
  norm_num at hS

/-- A genuine denominator-eight law has a nonzero, degree-ten odd
mask of even size from sixteen through 46. -/
theorem candidate (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%4096=0) ∨
    (degree 10 (mask F 2048) ∧ 16≤weight (mask F 2048) ∧
      weight (mask F 2048)≤46 ∧ 2∣weight (mask F 2048)) := by
  have hdiv := ExcludeFour.raw_divisible_2048 F h0 hpar hcap hpos
  let b (a : Word) := walsh F a/2048
  have hscale (a : Word) (ha : a∈labels) : walsh F a=2048*b a := by
    have h := hdiv a ha
    dsimp [b]
    omega
  by_cases hodd : ∃ a∈labels,b a%2=1
  · right
    have hDeg : degree 10 (mask F 2048) :=
      TriangularDegree.denominator_degree 3 (by decide) (by decide) F b hpar hscale
    have hMin : 16≤weight (mask F 2048) := by
      rw [ExcludeSevenSix.weight_mask]
      change 16≤(Finset.univ.filter (fun a : Label => b a.val%2=1)).card
      rw [DenominatorEleven.filter_count b]
      exact denominator_minweight 3 (by decide) (by decide) F b hpar hscale hodd
    have hBound := paired_mass F h0 hpos hdiv
    have hPos := paired_mass_pos F h0 hpar hcap hpos hdiv
    exact ⟨hDeg,hMin,by omega,by omega⟩
  · left
    intro a ha
    have h : b a%2≠1 := fun h=>hodd ⟨a,ha,h⟩
    rw [hscale a ha]
    omega

#print axioms candidate
end
end Zaremsky.EighthMask
