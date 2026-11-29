import ZaremskyEighthGoodPair

namespace Zaremsky.OutsideTriple
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Ordered distinct triples avoid any division in the moment calculation. -/
def triple (x : I→Int) : Int :=
  ∑ i : I, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j, x i*x j*x k

theorem scalar (x : I→Int) (h : ∀ i,x i=1 ∨ x i= -1) :
    triple x=(∑ i,x i)^3-(3*(Fintype.card I:Int)-2)*(∑ i,x i) := by
  let v : Int := ∑ i,x i
  let n : Int := Fintype.card I
  have hsq (i : I) : x i*x i=1 := by rcases h i with hi|hi <;> rw [hi] <;> decide
  have h₁ (i : I) : (∑ j∈Finset.univ.erase i,x j)=v-x i := by
    have H := Finset.sum_erase_add (Finset.univ:Finset I) x (Finset.mem_univ i)
    change (∑ j∈Finset.univ.erase i,x j)+x i=v at H
    omega
  have h₂ (i j : I) (hj : j∈Finset.univ.erase i) :
      (∑ k∈(Finset.univ.erase i).erase j,x k)=v-x i-x j := by
    have H := Finset.sum_erase_add (Finset.univ.erase i) x hj
    rw [h₁] at H
    omega
  have hInner (i : I) :
      (∑ j∈Finset.univ.erase i, ∑ k∈(Finset.univ.erase i).erase j,x i*x j*x k) =
      x i*(v^2-n+2)-2*v := by
    have hTerm (j : I) (hj : j∈Finset.univ.erase i) :
        (∑ k∈(Finset.univ.erase i).erase j,x i*x j*x k)=
        x i*(v-x i)*x j-x i := by
      rw [←Finset.mul_sum,h₂ i j hj]
      have H : x i*x j*x j=x i := by rw [mul_assoc,hsq,mul_one]
      ring_nf
      ring_nf at H
      linear_combination -H
    rw [Finset.sum_congr rfl hTerm,Finset.sum_sub_distrib,←Finset.mul_sum,h₁,Finset.sum_const,nsmul_eq_mul]
    have hc : ((Finset.univ.erase i).card:Int)=n-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
      have H : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
      change (((Fintype.card I-1):Nat):Int)=(Fintype.card I:Int)-1
      omega
    rw [hc]
    rcases h i with hi|hi <;> rw [hi] <;> ring
  unfold triple
  rw [Finset.sum_congr rfl (fun i _=>hInner i),Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  change v*(v^2-n+2)-n*(2*v)=v^3-(3*n-2)*v
  ring

theorem sum_moment {A K : Type*} [Fintype A] [Fintype K] [DecidableEq K]
    (M : EighthGoodPair.Law A K) (e : I↪K) :
    (∑ a,(M.n a:Int)*triple (fun i=>M.y a (e i)))=0 := by
  have h₀ (a : A) :
      (M.n a:Int)*triple (fun i=>M.y a (e i)) =
      ∑ i : I, ∑ j∈Finset.univ.erase i, ∑ k∈(Finset.univ.erase i).erase j,
        (M.n a:Int)*(M.y a (e i)*M.y a (e j)*M.y a (e k)) := by
    unfold triple
    simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun a _=>h₀ a),Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hji := Finset.ne_of_mem_erase hj
  have hkj := Finset.ne_of_mem_erase hk
  have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
  exact M.third _ _ _ (fun h=>hji (e.injective h.symm))
    (fun h=>hki (e.injective h.symm)) (fun h=>hkj (e.injective h.symm))

#print axioms scalar
#print axioms sum_moment
end Zaremsky.OutsideTriple
