import ZaremskyFinishMaskRanks

namespace Zaremsky.ActiveSupport
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight

variable {U I J : Type*} [AddCommGroup U] [Fintype U] [Fintype I] [Fintype J]

noncomputable def active (f : U→+ (I→Bit)) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ u,f u i=1)

theorem mem_active (f : U→+ (I→Bit)) (i : I) :
    i∈active f ↔ ∃ u,f u i=1 := by
  classical
  simp [active]

private theorem wt_sum (x : I→Bit) :
    weight x=∑ i,if x i=1 then 1 else (0:Nat) := by
  unfold weight
  rw [Finset.card_filter]

/-- Each active coordinate of a binary additive code is 1 on exactly
half of the code's directions. The identity includes zero columns. -/
theorem total_weight (f : U→+ (I→Bit)) :
    2*(∑ u,weight (f u))=(active f).card*Fintype.card U := by
  classical
  have ha (i : I) : 2*(∑ u : U,if f u i=1 then 1 else (0:Nat))=
      if i∈active f then Fintype.card U else 0 := by
    by_cases hi : i∈active f
    · obtain ⟨q,hq⟩ := (mem_active f i).mp hi
      let v (u : U) : Nat := if f u i=1 then 1 else 0
      have hshift : (∑ u,v (u+q))=∑ u,v u :=
        Fintype.sum_equiv (Equiv.addRight q) _ v (fun _=>rfl)
      have hPt (u : U) : v u+v (u+q)=1 := by
        have H : f (u+q) i=f u i+1 := by rw [map_add]; exact congrArg (f u i+·) hq
        have hbit : ∀ z : Bit,z=0 ∨ z=1 := by decide
        rcases hbit (f u i) with h|h <;> simp [v,H,h,show (1:Bit)+1=0 by decide]
      have hsum : (∑ u,(v u+v (u+q)))=Fintype.card U := by simp [hPt]
      rw [Finset.sum_add_distrib,hshift] at hsum
      rw [ite_eq_left hi]
      change 2*(∑ u,v u)=Fintype.card U
      omega
    · have H (u : U) : f u i≠1 := fun h=>hi ((mem_active f i).mpr ⟨u,h⟩)
      simp [hi,H]
  calc
    _ = ∑ i : I,2*(∑ u : U,if f u i=1 then 1 else (0:Nat)) := by
      simp only [wt_sum]
      rw [Finset.sum_comm,Finset.mul_sum]
    _ = ∑ i : I,if i∈active f then Fintype.card U else 0 :=
      Finset.sum_congr rfl (fun i _=>ha i)
    _ = _ := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      have he : Finset.univ.filter (fun x=>x∈active f)=active f := by ext; simp
      rw [he]
      norm_num

theorem active_mono (f : U→+ (I→Bit)) (g : U→+ (J→Bit))
    (h : ∀ u,weight (f u)≤weight (g u)) : (active f).card≤(active g).card := by
  have H := Nat.mul_le_mul_left 2 (Finset.sum_le_sum (s:=(Finset.univ:Finset U)) (fun u _=>h u))
  rw [total_weight f,total_weight g] at H
  exact Nat.le_of_mul_le_mul_right H Fintype.card_pos

theorem weight_eq_of_active_eq (f : U→+ (I→Bit)) (g : U→+ (J→Bit))
    (h : ∀ u,weight (f u)≤weight (g u)) (he : (active f).card=(active g).card) :
    ∀ u,weight (f u)=weight (g u) := by
  have hF := total_weight f
  have hG := total_weight g
  rw [he] at hF
  have eq : (∑ u,weight (f u))=∑ u,weight (g u) := by omega
  exact fun u => (Finset.sum_eq_sum_iff_of_le (fun u _=>h u)).mp eq u (Finset.mem_univ _)

#print axioms total_weight
#print axioms weight_eq_of_active_eq
end Zaremsky.ActiveSupport
