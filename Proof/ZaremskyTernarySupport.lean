import ZaremskyTernaryModel

namespace Zaremsky.TernarySupport
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.RecoveryCandidate Zaremsky.TernaryModel

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G]
  [DecidableEq G] [Fintype R]

def supp (l : Index→T) : Finset Index := Finset.univ.filter (fun i=>l i≠0)

theorem of_sign_nonzero (s : T) (hs : s≠0) : s*s=1 :=
  (by decide : ∀ e : T,e≠0 → e*e=1) s hs

/-- Projectively distinct sign columns have no nonzero ternary
dependency on at most three columns. -/
theorem short_free (M : Model G R) (l : Index→T) (hl : (supp l).card≤3)
    (h : ∀ r,(∑ i,M.Y r i*l i)=0) : l=0 := by
  classical
  let S := supp l
  change S.card≤3 at hl
  have hC (i : Index) (hi : i∈S) : l i*l i=1 := of_sign_nonzero _ (Finset.mem_filter.mp hi).2
  have hf (r : R) : (∑ i∈S,M.Y r i*l i)=0 := by
    rw [Finset.sum_subset (Finset.subset_univ S)]
    · exact h r
    · intro i _ hi
      have v : l i=0 := by simpa [S,supp] using hi
      rw [v,mul_zero]
  have hR : Nonempty R := Fintype.card_pos_iff.mp (by rw [M.countR]; decide)
  have hs : S.card=0 ∨ S.card=1 ∨ S.card=2 ∨ S.card=3 := by omega
  rcases hs with hs|hs|hs|hs
  · funext i
    have hE := Finset.card_eq_zero.mp hs
    have hz : i∉S := by rw [hE]; simp
    simpa [S,supp] using hz
  · exfalso
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hs
    let r := Classical.choice hR
    have hZ := hf r
    rw [hi,Finset.sum_singleton] at hZ
    have hT : i∈S := by rw [hi]; simp
    have hY := M.ysq r i
    have hL := hC i hT
    rcases mul_eq_zero.mp hZ with h|h
    · rw [h,zero_mul] at hY; exact zero_ne_one hY
    · rw [h,zero_mul] at hL; exact zero_ne_one hL
  · exfalso
    obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp hs
    have hi : i∈S := by rw [hij']; simp
    have hj : j∈S := by rw [hij']; simp
    have hu : (-(l i*l j))*(-(l i*l j))=1 := by
      calc
        _ = (l i*l i)*(l j*l j) := by ring
        _ = _ := by rw [hC i hi,hC j hj,mul_one]
    apply M.independent_pair i j hij _ hu
    intro r
    have hf := hf r
    rw [hij',Finset.sum_insert (by simpa using hij),Finset.sum_singleton] at hf
    linear_combination l i*hf - M.Y r i*(hC i hi)
  · exfalso
    obtain ⟨i,j,k,hij,hik,hjk,hijk⟩ := Finset.card_eq_three.mp hs
    have hi : i∈S := by rw [hijk]; simp
    have hj : j∈S := by rw [hijk]; simp
    have hk : k∈S := by rw [hijk]; simp
    have hu : (l i*l j)*(l i*l j)=1 := by
      calc
        _ = (l i*l i)*(l j*l j) := by ring
        _ = _ := by rw [hC i hi,hC j hj,mul_one]
    apply M.independent_pair i j hij _ hu
    intro r
    have hh := hf r
    rw [hijk,Finset.sum_insert (by simp [hij,hik]),Finset.sum_insert (by simpa using hjk),Finset.sum_singleton] at hh
    have hSq (q : Index) (hq : q∈S) : (M.Y r q*l q)*(M.Y r q*l q)=1 := by
      rw [mul_mul_mul_comm,M.ysq,hC q hq,mul_one]
    have hEval : ∀ a b c : T,a*a=1 → b*b=1 → c*c=1 → a+b+c=0 → a=b := by decide
    have hh' : M.Y r i*l i=M.Y r j*l j := hEval _ _ _ (hSq i hi) (hSq j hj) (hSq k hk)
      (by rwa [←add_assoc] at hh)
    linear_combination l i*hh' - M.Y r i*(hC i hi)

#print axioms short_free
end Zaremsky.TernarySupport
