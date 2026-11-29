import ZaremskyShortTradeFlat

namespace Zaremsky.ShortTrade
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.VolumeForms

noncomputable section

def Moments {n : Nat} (D : Cube n → Int) : Prop :=
  (∑ x, D x)=0 ∧
  (∀ i : Fin n, (∑ x, D x * ((x i).val : Int))=0) ∧
  ∀ i j : Fin n, (∑ x, D x * ((x i).val : Int)*((x j).val : Int))=0

def oddRows {n : Nat} (D : Cube n → Int) : Finset (Cube n) :=
  Finset.univ.filter (fun x => D x % 2=1)

def variation {n : Nat} (D : Cube n → Int) : Nat := ∑ x, (D x).natAbs

private theorem cast_moment (f : Cube n → Int) (h : ∑ x, f x=0) :
    (∑ x, (f x:Bit))=0 := by
  have H := congrArg (fun i : Int => (i:Bit)) h
  simpa only [Int.cast_sum,Int.cast_zero] using H

private theorem val_cast (x : Bit) : ((x.val : Int):Bit)=x := by
  push_cast
  exact ZMod.natCast_zmod_val x

/-- Ordinary coordinate moments suffice. Arbitrary affine tests
are only needed after reduction modulo two. -/
theorem coordinate_odd_orthogonal (D : Cube n → Int) (h : Moments D) :
    QuadraticOrth (oddRows D) := by
  classical
  let C (x : Cube n) : Bit := D x
  have h₀ : (∑ x, C x)=0 := cast_moment _ h.1
  have h₁ (i : Fin n) : (∑ x, C x*x i)=0 := by
    have H := cast_moment _ (h.2.1 i)
    simpa only [C,Int.cast_mul,val_cast] using H
  have h₂ (i j : Fin n) : (∑ x, C x*x i*x j)=0 := by
    have H := cast_moment _ (h.2.2 i j)
    simpa only [C,Int.cast_mul,val_cast] using H
  let coeff (a : Dual (Cube n)) (i : Fin n) := a (Pi.basisFun Bit (Fin n) i)
  have ha (a : Dual (Cube n)) (x : Cube n) : a x = ∑ i : Fin n, coeff a i*x i := by
    let E := Pi.basisFun Bit (Fin n)
    have h := congrArg a (E.sum_repr x)
    rw [map_sum] at h
    simp only [map_smul,smul_eq_mul] at h
    simpa only [coeff,E,Pi.basisFun_repr,mul_comm (a:=a _)] using h.symm
  have hA (a : Dual (Cube n)) : (∑ x, C x*a x)=0 := by
    simp only [ha a,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have h (x : Cube n) : C x*(coeff a i*x i) = coeff a i*(C x*x i) := by ring
    simp only [h,← Finset.mul_sum,h₁,mul_zero]
  have hB (a b : Dual (Cube n)) : (∑ x, C x*a x*b x)=0 := by
    simp only [ha a,ha b,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    have he (x : Cube n) :
        C x*(coeff a i*x i)*(coeff b j*x j) =
        (coeff a i*coeff b j)*(C x*x i*x j) := by ring
    simp only [he,← Finset.mul_sum,h₂,mul_zero]
  intro a b c d
  have hTest : (∑ x, C x*((c+a x)*(d+b x)))=0 := by
    have he (x : Cube n) :
        C x*((c+a x)*(d+b x)) = (c*d)*C x+c*(C x*b x)+d*(C x*a x)+C x*a x*b x := by ring
    simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,h₀,hA,hB,mul_zero,add_zero]
  have hR (x : Cube n) : C x*((c+a x)*(d+b x)) =
      if D x%2=1 then (c+a x)*(d+b x) else 0 := by
    by_cases hz : D x%2=1
    · have e : C x=1 := (ZMod.intCast_eq_intCast_iff' _ 1 2).mpr hz
      simp [e,hz]
    · have hh : D x%2=0 := by omega
      have e : C x=0 := (ZMod.intCast_eq_intCast_iff' _ 0 2).mpr hh
      simp [e,hz]
  simp only [hR,← Finset.sum_filter] at hTest
  exact hTest

theorem oddRows_card_le (D : Cube n → Int) : (oddRows D).card ≤ variation D := by
  classical
  have h (x : Cube n) : (if D x%2=1 then 1 else 0 : Nat) ≤ (D x).natAbs := by
    split
    · rename_i he
      have hn : D x≠0 := by omega
      exact Nat.pos_of_ne_zero (fun h => hn (Int.natAbs_eq_zero.mp h))
    · omega
  have hS := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => h x)
  simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,oddRows,variation,Nat.cast_id] using hS

private theorem divide_moments (D E : Cube n → Int) (h : Moments D)
    (he : ∀ x, D x=2*E x) : Moments E := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  simp only [he,← Finset.mul_sum,mul_assoc] at h₀ h₁ h₂
  refine ⟨by omega,fun i => by have hh := h₁ i; omega,fun i j => ?_⟩
  have hh := h₂ i j
  simp only [mul_assoc] at ⊢ hh
  omega

theorem trade_minimum (D : Cube n → Int) (h : Moments D) (hn : ∃ x, D x≠0) :
    8 ≤ variation D := by
  generalize hv : variation D=k
  induction k using Nat.strong_induction_on generalizing D with
  | ind k ih =>
    by_cases he : (oddRows D).Nonempty
    · have hle := oddRows_card_le D
      have hh := quadratic_minimum _ (coordinate_odd_orthogonal D h) he
      omega
    · have heven (x : Cube n) : D x%2=0 := by
        by_contra! hh
        have h1 : D x%2=1 := by omega
        exact he ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1⟩⟩
      let E (x : Cube n) := D x/2
      have hE (x : Cube n) : D x=2*E x := by have h := heven x; dsimp [E]; omega
      have hV : variation D=2*variation E := by
        unfold variation
        simp only [hE,Int.natAbs_mul,← Finset.mul_sum]
        rfl
      have hnE : ∃ x, E x≠0 := by
        obtain ⟨x,hx⟩ := hn
        exact ⟨x,by intro hh; rw [hE,hh,mul_zero] at hx; contradiction⟩
      have hp : 0<variation E := by
        obtain ⟨x,hx⟩ := hnE
        have h := Finset.single_le_sum (f:=fun x => (E x).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ x)
        exact (Nat.pos_of_ne_zero (fun h => hx (Int.natAbs_eq_zero.mp h))).trans_le h
      have hL : variation E<k := by omega
      have hm := ih _ hL E (divide_moments D E h hE) hnE rfl
      omega

/-- Multiplicities cannot all be even in a trade of variation at most ten. -/
theorem trade_has_odd (D : Cube n → Int) (h : Moments D) (hn : ∃ x, D x≠0)
    (hv : variation D≤10) : (oddRows D).Nonempty := by
  by_contra he
  let E (x : Cube n) := D x/2
  have hE (x : Cube n) : D x=2*E x := by
    have hh : D x%2≠1 := fun he' => he ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩⟩
    dsimp [E]
    omega
  have hw : variation D=2*variation E := by
    unfold variation
    simp only [hE,Int.natAbs_mul,← Finset.mul_sum]
    rfl
  have hnE : ∃ x, E x≠0 := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,fun hh => hx (by rw [hE x,hh,mul_zero])⟩
  have hmin := trade_minimum E (divide_moments D E h hE) hnE
  omega

/-- The odd rows in a nonzero short coordinate trade form a genuine affine three-flat. -/
theorem short_trade_odd_flat (D : Cube n → Int) (h : Moments D) (hn : ∃ x, D x≠0)
    (hv : variation D≤10) :
    ∃ (o : Cube n) (H : Submodule Bit (Cube n)), Nat.card H=8 ∧
      ∀ x, D x%2=1 ↔ x-o ∈ H := by
  obtain ⟨o,H,hH,he⟩ := short_support_is_flat (oddRows D) (coordinate_odd_orthogonal D h)
    (trade_has_odd D h hn hv) ((oddRows_card_le D).trans hv)
  exact ⟨o,H,hH,fun x => by simpa [oddRows] using he x⟩

#print axioms short_trade_odd_flat
end
end Zaremsky.ShortTrade
