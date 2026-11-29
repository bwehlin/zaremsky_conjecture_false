import ZaremskyEighthShortWeights

namespace Zaremsky.EighthPhysical
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples Zaremsky.WalshNorm
open Zaremsky.TailContainer Zaremsky.AffineBaseline Zaremsky.EighthMask
open Zaremsky.QuadraticWeight Zaremsky.MaskChart

set_option maxRecDepth 4096
noncomputable section

def residual (F : Word→Int) : Nat := ∑ a : Label, counts F a/2

def disagreement (F : Word→Int) (a₀ x : Label) : Nat :=
  ∑ a : Label, if χ x.val a.val=χ x.val a₀.val then 0 else counts F a/2

private theorem chi_square (a b : Word) : χ a b*χ a b=1 := by
  rcases chi_cases a b with h|h <;> rw [h] <;> decide

private theorem chi_twist (a b c : Word) :
    χ a b*χ a c=1-2*(if χ a b=χ a c then 0 else 1) := by
  rcases chi_cases a b with h|h <;> rcases chi_cases a c with h'|h' <;>
    rw [h,h'] <;> decide

theorem disagreement_le (F : Word→Int) (a₀ x : Label) :
    disagreement F a₀ x≤residual F := by
  unfold disagreement residual
  exact Finset.sum_le_sum (fun a _=>by split <;> omega)

/-- On an annihilator test all odd slots agree. Only the paired
slots contribute to the attenuation of the value after twisting. -/
theorem twisted_value (F : Word→Int) (a₀ x : Label)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels,0≤walsh F a)
    (hdiv : ∀ a∈labels,walsh F a%2048=0)
    (hAgree : ∀ a : Label,(walsh F a.val/2048)%2=1 → χ x.val a.val=χ x.val a₀.val) :
    2*(χ x.val a₀.val*F x.val)=12-(disagreement F a₀ x:Int) := by
  have hW (a : Label) : walsh F a.val=2048*(counts F a:Int) := by
    have h := hdiv _ a.property
    rw [counts_cast F hpos]
    omega
  have hMassN := counts_sum F h0 hpos hdiv
  have hMass : (∑ a : Label,(counts F a:Int))=48 := by exact_mod_cast hMassN
  have hWal := walsh_involution F x.val x.property
  rw [walsh_sum] at hWal
  simp only [hW, mul_assoc,←Finset.mul_sum] at hWal
  have hW' : (∑ a : Label,(counts F a:Int)*χ x.val a.val)=8*F x.val := by omega
  have hPt (a : Label) : (counts F a:Int)*(χ x.val a.val*χ x.val a₀.val)=
      (counts F a:Int)-4*(if χ x.val a.val=χ x.val a₀.val then 0 else (counts F a/2:Nat):Int) := by
    by_cases h : χ x.val a.val=χ x.val a₀.val
    · rw [h,chi_square,ite_eq_left rfl]
      ring
    · have he := counts_cast F hpos a
      have hEven : (counts F a:Int)%2=0 := by
        by_cases hh : (counts F a:Int)%2=1
        · exact (h (hAgree a (he ▸ hh))).elim
        · omega
      rw [chi_twist,ite_eq_right h,ite_eq_right h]
      push_cast
      omega
  have hS := Finset.sum_congr (show (Finset.univ:Finset Label)=Finset.univ from rfl) (fun a _=>hPt a)
  simp only [←mul_assoc,←Finset.sum_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hMass,hW'] at hS
  have hD : (∑ a : Label,
      (if χ x.val a.val=χ x.val a₀.val then 0 else (counts F a/2:Nat):Int))=(disagreement F a₀ x:Int) := by
    unfold disagreement
    push_cast
    rfl
  rw [hD] at hS
  rcases chi_cases x.val a₀.val with h|h <;> rw [h] at hS ⊢ <;> omega

/-- In a mask of at least 32 odd slots, the annihilator is represented
by an even code of residual disagreements which dominates physical
Hamming weight pointwise. -/
theorem physical_weight (F : Word→Int) (a₀ : Label) (x : V)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels,0≤walsh F a)
    (hdiv : ∀ a∈labels,walsh F a%2048=0)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hm : residual F≤8)
    (hAgree : ∀ a : Label,(walsh F a.val/2048)%2=1 →
      χ (encode x).val a.val=χ (encode x).val a₀.val) :
    PolarPhysical.weight x≤disagreement F a₀ (encode x) ∧
      2∣disagreement F a₀ (encode x) := by
  have h := twisted_value F a₀ (encode x) h0 hpos hdiv hAgree
  have hD := disagreement_le F a₀ (encode x)
  let t := disagreement F a₀ (encode x)
  change t≤residual F at hD
  change 2*(χ (encode x).val a₀.val*F (encode x).val)=12-(t:Int) at h
  have hC := hcap _ (encode x).property
  let p := PolarPhysical.weight x
  have hp := PolarPhysical.weight_le x
  have he : p%2=0 := by dsimp [p]; rw [PolarPhysical.weight_eq,fullWeight]; omega
  unfold w at hC
  rw [←PolarPhysical.weight_eq] at hC
  change -(max (6-(p:Int)/2) (-(6-(p:Int)/2)))≤F (encode x).val ∧
    F (encode x).val≤max (6-(p:Int)/2) (-(6-(p:Int)/2)) at hC
  have hP : (p:Int)%2=0 := by exact_mod_cast he
  have hBound : (p:Int)≤t := by
    rcases chi_cases (encode x).val a₀.val with h'|h' <;> rw [h'] at h <;> omega
  exact ⟨by exact_mod_cast hBound,by omega⟩

#print axioms twisted_value
#print axioms physical_weight
end
end Zaremsky.EighthPhysical
