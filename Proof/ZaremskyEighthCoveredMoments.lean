import ZaremskyEighthCoveredScalars

namespace Zaremsky.EighthCoveredMoments
open scoped BigOperators

section sums
variable {I : Type*} [Fintype I] [DecidableEq I]

private def off (i : I) := (Finset.univ : Finset I).erase i

private theorem off_sum (i : I) (f : I → Int) :
    (∑ j ∈ off i, f j) = (∑ j, f j)-f i := by
  have h := Finset.sum_erase_add (Finset.univ : Finset I) f (Finset.mem_univ i)
  exact eq_sub_of_add_eq h

private theorem off_two_sum (i j : I) (hj : j ∈ off i) (f : I → Int) :
    (∑ k ∈ (off i).erase j, f k) = (∑ k, f k)-f i-f j := by
  have h := Finset.sum_erase_add (off i) f hj
  rw [off_sum] at h
  exact eq_sub_of_add_eq h

private theorem off_const (i : I) (v : Int) :
    (∑ _j ∈ off i, v) = (Fintype.card I-1)*v := by
  rw [off_sum]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

private theorem off_two_const (i j : I) (hj : j ∈ off i) (v : Int) :
    (∑ _k ∈ (off i).erase j, v) = (Fintype.card I-2)*v := by
  rw [off_two_sum i j hj]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

private theorem pair_row (x : I → Int) (hx : ∀ i, x i^2=1) :
    (∑ i, ∑ j ∈ off i, x i*x j) =
      (∑ i, x i)^2-Fintype.card I := by
  calc
    _ = ∑ i, ((∑ j, x j)*x i-1) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [←Finset.mul_sum,off_sum]
      linear_combination -hx i
    _ = _ := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum]
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

private theorem triple_row (x : I → Int) (hx : ∀ i, x i^2=1) :
    (∑ i, ∑ j ∈ off i, ∑ k ∈ (off i).erase j, x i*x j*x k) =
      (∑ i,x i)^3-(3*(Fintype.card I : Int)-2)*(∑ i,x i) := by
  let T := ∑ i,x i
  have hl (i : I) : (∑ j ∈ off i, ∑ k ∈ (off i).erase j, x i*x j*x k) =
      T*(∑ j ∈ off i, x i*x j)-(∑ j ∈ off i, x j)-(∑ _j ∈ off i, x i) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←Finset.mul_sum,off_two_sum i j hj]
    change x i*x j*(T-x i-x j)=_
    linear_combination -(x j)*hx i-(x i)*hx j
  simp only [hl,Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, pair_row x hx]
  simp_rw [(fun i => off_sum i x), off_const]
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change T*(T^2-↑(Fintype.card I))-(↑(Fintype.card I)*T-T)-(↑(Fintype.card I)-1)*T=_
  ring

end sums

variable {R I : Type*} [Fintype R] [Fintype I]

/-- Exact sample counts rule out the intermediate uncovered range. The
residual indices are arbitrary finite types, so this uses no table of rows. -/
theorem gap (x : R → I → Int) (p : Int) (hp : 4 ≤ p ∧ p ≤ 8)
    (hi : (Fintype.card I : Int)=p) (hr : (Fintype.card R : Int)=18+2*p)
    (hx : ∀ r i, x r i=1 ∨ x r i= -1)
    (hfirst : ∀ i, (∑ r, x r i)=22-2*p)
    (hpair : ∀ i j, i≠j → (∑ r, x r i*x r j)≤2*p-6)
    (htriple : ∀ i j k, i≠j → i≠k → j≠k →
      (∑ r, x r i*x r j*x r k)=30-2*p) : False := by
  classical
  let K (r : R) := ∑ i : I, if x r i=1 then (0:Int) else 1
  let A := ∑ r,K r
  let L := ∑ r,K r*(K r-1)
  let Q := ∑ r,K r*(K r-1)^2
  have hK (r : R) : 0 ≤ K r := Finset.sum_nonneg (fun i _ => by split <;> omega)
  have ht (r : R) : (∑ i, x r i)=p-2*K r := by
    have he (i : I) : x r i=1-2*(if x r i=1 then (0:Int) else 1) := by
      rcases hx r i with h|h <;> simp [h]
    rw [Finset.sum_congr rfl (fun i _ => he i)]
    simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,hi,K]
  have hpow (r : R) (i : I) : x r i^2=1 := by rcases hx r i with h|h <;> norm_num [h]
  have hA : A=2*p*(p-1) := by
    have h : (∑ r, ∑ i, x r i) = p*(22-2*p) := by
      rw [Finset.sum_comm]
      simp only [hfirst,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hi]
    simp only [ht,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hr] at h
    change (18+2*p)*p-2*A=_ at h
    nlinarith only [h]
  have hpairs : (∑ r, ((p-2*K r)^2-p)) ≤ p*(p-1)*(2*p-6) := by
    have he (i j : I) (hj : j ∈ off i) : (∑ r,x r i*x r j)≤2*p-6 :=
      hpair i j (Ne.symm (Finset.mem_erase.mp hj).1)
    have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
      Finset.sum_le_sum (s:=off i) (he i))
    simp_rw [off_const] at hb
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hi] at hb
    simp_rw [Finset.sum_comm (s:=off _) (t:=Finset.univ)] at hb
    rw [Finset.sum_comm] at hb
    simp only [pair_row _ (hpow _),ht,hi] at hb
    simpa only [mul_assoc] using hb
  have htriples : (∑ r, ((p-2*K r)^3-(3*p-2)*(p-2*K r))) =
      p*(p-1)*(p-2)*(30-2*p) := by
    have he (i j : I) (hj : j ∈ off i) (k : I) (hk : k ∈ (off i).erase j) :
        (∑ r,x r i*x r j*x r k)=30-2*p :=
      htriple i j k (Ne.symm (Finset.mem_erase.mp hj).1)
        (Ne.symm (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1)
        (Ne.symm (Finset.mem_erase.mp hk).1)
    have h (i : I) : (∑ j ∈ off i, ∑ k ∈ (off i).erase j, ∑ r,x r i*x r j*x r k) =
      (p-1)*((p-2)*(30-2*p)) := by
      rw [←show (Fintype.card I : Int)-1=p-1 by rw [hi],←off_const i]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←show (Fintype.card I : Int)-2=p-2 by rw [hi],←off_two_const i j hj]
      exact Finset.sum_congr rfl (he i j hj)
    have H := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => h i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hi] at H
    simp_rw [Finset.sum_comm (s:= (off _).erase _) (t:=Finset.univ)] at H
    simp_rw [Finset.sum_comm (s:=off _) (t:=Finset.univ)] at H
    rw [Finset.sum_comm] at H
    simp only [triple_row _ (hpow _),ht,hi] at H
    calc
      _ = p*((p-1)*((p-2)*(30-2*p))) := H
      _ = _ := by ring
  have hpair' : L≤(p-4)*A := by
    have he (r : R) : (p-2*K r)^2-p=(p^2-p)+(4-4*p)*K r+4*(K r*(K r-1)) := by ring
    simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hr] at hpairs
    change (18+2*p)*(p^2-p)+(4-4*p)*A+4*L ≤ _ at hpairs
    have hz : (18+2*p)*(p^2-p)+(4-4*p)*A+4*L-p*(p-1)*(2*p-6)=4*(L-(p-4)*A) := by
      linear_combination -12*hA
    omega
  have htriple' : 2*Q-(3*p-4)*L+p*(p-2)*A=0 := by
    have he (r : R) : (p-2*K r)^3-(3*p-2)*(p-2*K r)=
        (p^3-(3*p-2)*p)+(-6*p^2+18*p-12)*K r+(12*p-16)*(K r*(K r-1))+
        (-8)*(K r*(K r-1)^2) := by ring
    simp only [he,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,hr] at htriples
    change (18+2*p)*(p^3-(3*p-2)*p)+(-6*p^2+18*p-12)*A+(12*p-16)*L+(-8)*Q = _ at htriples
    have hz : 4*(2*Q-(3*p-4)*L+p*(p-2)*A)=0 := by
      linear_combination -htriples - 2*(p-3)*(p-2)*hA
    omega
  exact EighthCoveredScalars.gap p K hp hK hA hpair' htriple'

#print axioms gap
end Zaremsky.EighthCoveredMoments
