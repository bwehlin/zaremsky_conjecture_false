import ZaremskyShortTradePivot

namespace Zaremsky.ShortTrade
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.VolumeForms
abbrev Trip := CubicContractions.Trip

private theorem bit_sum (f : Bit → Int) : (∑ x, f x) = f 0+f 1 := by
  have he : (Finset.univ : Finset Bit)={0,1} := by decide
  rw [he,Finset.sum_insert (by decide : (0:Bit)∉({1}:Finset Bit)),Finset.sum_singleton]

theorem trip_cases (v : Trip) :
    v=(0,0,0) ∨ v=(0,0,1) ∨ v=(0,1,0) ∨ v=(0,1,1) ∨
    v=(1,0,0) ∨ v=(1,0,1) ∨ v=(1,1,0) ∨ v=(1,1,1) := by
  revert v
  decide

def topPhase (v : Trip) : Int := phase (v.1+v.2.1+v.2.2)

theorem topPhase_sign (v : Trip) : topPhase v=1 ∨ topPhase v= -1 := by
  revert v
  decide

theorem cube3_top (f : Trip → Int)
    (h₀ : ∑ v, f v=0)
    (h₁ : ∑ v, f v*(v.1.val:Int)=0)
    (h₂ : ∑ v, f v*(v.2.1.val:Int)=0)
    (h₃ : ∑ v, f v*(v.2.2.val:Int)=0)
    (h₁₂ : ∑ v, f v*(v.1.val:Int)*(v.2.1.val:Int)=0)
    (h₁₃ : ∑ v, f v*(v.1.val:Int)*(v.2.2.val:Int)=0)
    (h₂₃ : ∑ v, f v*(v.2.1.val:Int)*(v.2.2.val:Int)=0) :
    ∀ v, f v=f (0,0,0)*topPhase v := by
  simp only [Fintype.sum_prod_type,bit_sum] at h₀ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have h0' : ZMod.val (0:Bit)=0 := by decide
  have h1' : ZMod.val (1:Bit)=1 := by decide
  simp only [h0',h1',Nat.cast_zero,Nat.cast_one,Int.mul_zero,Int.mul_one,add_zero,zero_add]
    at h₀ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  intro v
  rcases trip_cases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [(show topPhase (0,0,0) = 1 by decide),
    (show topPhase (0,0,1) = -1 by decide),
    (show topPhase (0,1,0) = -1 by decide),
    (show topPhase (0,1,1) = 1 by decide),
    (show topPhase (1,0,0) = -1 by decide),
    (show topPhase (1,0,1) = 1 by decide),
    (show topPhase (1,1,0) = 1 by decide),
    (show topPhase (1,1,1) = -1 by decide),mul_one,mul_neg_one]
  all_goals omega

theorem twisted_top_sum (A a b c : Bit) :
    (∑ v : Trip, topPhase v * phase (A+a*v.1+b*v.2.1+c*v.2.2))=0 ∨
    (∑ v : Trip, topPhase v * phase (A+a*v.1+b*v.2.1+c*v.2.2))=8 ∨
    (∑ v : Trip, topPhase v * phase (A+a*v.1+b*v.2.1+c*v.2.2))= -8 := by
  revert A a b c
  decide

noncomputable def project {n : Nat} (P : Cube n → Trip) (D : Cube n → Int) (v : Trip) : Int :=
  ∑ x, if P x=v then D x else 0

theorem project_sum {n : Nat} (P : Cube n → Trip) (D : Cube n → Int) (g : Trip → Int) :
    (∑ v, project P D v * g v)=∑ x, D x*g (P x) := by
  classical
  unfold project
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (P x)]
  · simp
  · exact fun b _ hb => by simp [Ne.symm hb]
  · simp

/-- A projection to three selected coordinates has only the top Fourier mode. -/
theorem projected_top (D : Cube n → Int) (h : Moments D) (i j k : Fin n) :
    let P (x : Cube n) : Trip := (x i,x j,x k)
    ∀ v, project P D v=project P D (0,0,0)*topPhase v := by
  let P (x : Cube n) : Trip := (x i,x j,x k)
  change ∀ v, project P D v=project P D (0,0,0)*topPhase v
  apply cube3_top
  · simpa only [one_mul,mul_one] using (project_sum P D (fun _ => 1)).trans (by simpa using h.1)
  · exact (project_sum P D (fun v => v.1.val)).trans (h.2.1 i)
  · exact (project_sum P D (fun v => v.2.1.val)).trans (h.2.1 j)
  · exact (project_sum P D (fun v => v.2.2.val)).trans (h.2.1 k)
  · have H := project_sum P D (fun v => (v.1.val:Int)*v.2.1.val)
    simpa only [← mul_assoc] using H.trans (by simpa only [mul_assoc] using h.2.2 i j)
  · have H := project_sum P D (fun v => (v.1.val:Int)*v.2.2.val)
    simpa only [← mul_assoc] using H.trans (by simpa only [mul_assoc] using h.2.2 i k)
  · have H := project_sum P D (fun v => (v.2.1.val:Int)*v.2.2.val)
    simpa only [← mul_assoc] using H.trans (by simpa only [mul_assoc] using h.2.2 j k)

#print axioms projected_top
end Zaremsky.ShortTrade
