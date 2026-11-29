import ZaremskyQuadraticWeight

namespace Zaremsky.SliceSurplus
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices

variable {W Y : Type*} [AddCommGroup W] [Fintype W] [AddCommGroup Y] [Fintype Y]

omit [AddCommGroup W] [AddCommGroup Y] in
theorem weight_sum (f : W × Y → Bit) :
    weight f = ∑ y : Y, weight (fun x : W => f (x,y)) := by
  classical
  unfold weight
  have H (g : W × Y → Bit) :
      ((Finset.univ.filter (fun p => g p = 1)).card : Nat) =
        ∑ p : W × Y, if g p = 1 then 1 else 0 := by
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [H,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

/-- A binary cubic with a zero base slice and weight below one quarter
has at most one nonminimal parallel slice, provided all other slices
are nonzero. Every nonzero slice has weight below one half. -/
theorem at_most_one (n : Nat) (hn : Fintype.card W = 2^n) (f : W × Y → Bit)
    (hf : degree 3 f) (hz : ∀ x, f (x,0) = 0)
    (hne : ∀ y : Y, y ≠ 0 → 0 < weight (fun x : W => f (x,y)))
    (hs : 4 * weight f < Fintype.card W * Fintype.card Y) :
    (∀ y : Y, 2 * weight (fun x : W => f (x,y)) < Fintype.card W) ∧
    (∀ y z : Y, y ≠ 0 → z ≠ 0 → y ≠ z →
      4 * weight (fun x : W => f (x,y)) = Fintype.card W ∨
      4 * weight (fun x : W => f (x,z)) = Fintype.card W) := by
  classical
  let m := Fintype.card W
  let g (y : Y) := weight (fun x : W => f (x,y))
  let U := (Finset.univ : Finset Y).erase 0
  let e (y : Y) : Int := 4 * (g y : Int) - (m : Int)
  have hM : 0 < m := Fintype.card_pos
  have h0 : g 0 = 0 := by simp [g,weight,hz,show (0:Bit) ≠ 1 by decide]
  have hgap (y : Y) (hy : y ≠ 0) : 4*g y = m ∨ 3*m ≤ 8*g y := by
    refine weight_gap n hn _ ?_ (hne y hy)
    have h := slice_degree_two hf (AddMonoidHom.inl W Y) 0
      (fun x => by simpa using hz x) (0,y)
    simpa using h
  have hnneg (y : Y) (hy : y ∈ U) : 0 ≤ e y := by
    have hh := hgap y (Finset.mem_erase.mp hy).1
    dsimp [e]
    omega
  have hcard : U.card + 1 = Fintype.card Y := by
    have h : 0 < Fintype.card Y := Fintype.card_pos
    rw [show U.card = Fintype.card Y - 1 by simp [U,Finset.card_erase_of_mem (Finset.mem_univ (0:Y))]]
    omega
  have hsum : (∑ y ∈ U, g y) = weight f := by
    have he := Finset.sum_erase_add (Finset.univ : Finset Y) g (Finset.mem_univ (0:Y))
    rw [h0,add_zero] at he
    exact he.trans (weight_sum f).symm
  have hexpand : (∑ y ∈ U, e y) + (m : Int) = 4 * (weight f : Int) - (m : Int)*(Fintype.card Y : Int) + 2*(m : Int) := by
    have hcard' : ((U.card : Nat) : Int) + 1 = (Fintype.card Y : Int) := by exact_mod_cast hcard
    have hsum' : (∑ y ∈ U, (g y : Int)) = (weight f : Int) := by exact_mod_cast hsum
    dsimp only [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum',Finset.sum_const,nsmul_eq_mul,← hcard']
    ring
  have he : (∑ y ∈ U, e y) < (m : Int) := by
    have hs' : 4 * (weight f : Int) < (m : Int) * (Fintype.card Y : Int) := by exact_mod_cast hs
    omega
  constructor
  · intro y
    by_cases hy : y=0
    · change 2 * g y < m
      simp [hy,h0,hM]
    · have hsub : ({y} : Finset Y) ⊆ U := by simp [U,hy]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnneg x hx)
      simp only [Finset.sum_singleton] at hle
      change 4*(g y:Int)-(m:Int) ≤ ∑ x ∈ U, e x at hle
      change 2 * g y < m
      omega
  · intro y z hy hz' hyz
    change 4 * g y = m ∨ 4 * g z = m
    by_contra! hh
    have hgy := (hgap y hy).resolve_left hh.1
    have hgz := (hgap z hz').resolve_left hh.2
    have hsub : ({y,z} : Finset Y) ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [U,hy]
      · obtain rfl := Finset.mem_singleton.mp hx
        simp [U,hz']
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnneg x hx)
    rw [Finset.sum_pair hyz] at hle
    change (4*(g y:Int)-(m:Int))+(4*(g z:Int)-(m:Int)) ≤ ∑ x ∈ U, e x at hle
    omega

#print axioms at_most_one
end Zaremsky.SliceSurplus
