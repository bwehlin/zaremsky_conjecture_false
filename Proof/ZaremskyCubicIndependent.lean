import ZaremskyCubicTwoFlat

namespace Zaremsky.CubicIndependent
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight Zaremsky.AffineBaseline
open Zaremsky.QuadraticWalsh Zaremsky.QuadraticPolar

variable {W : Type*} [AddCommGroup W] [Fintype W]

theorem bias_index_identity (q : W → Bit) (B : RankTwoPolar.Form W)
    (hB : ∀ x t, B t x = q (x+t)+q x+q t+q 0)
    (hp : 0 < transform q 0) :
    (B.ker.index : Int) * (transform q 0)^2 = (Fintype.card W : Int)^2 := by
  classical
  have he := square_dichotomy q B hB hp (0 : W →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true] at he
  have hN := B.ker.card_mul_index
  rw [radical_card_eq,Nat.card_eq_fintype_card] at hN
  have h : ((radical B).card : Int)*(B.ker.index : Int) = (Fintype.card W : Int) := by exact_mod_cast hN
  rw [he,pow_two,← h]
  ring

theorem exceptional_index (n : Nat) (hn : Fintype.card W = 2^n)
    (q : W → Bit) (B : RankTwoPolar.Form W)
    (hB : ∀ x t, B t x = q (x+t)+q x+q t+q 0)
    (hlo : Fintype.card W < 4 * weight q) (hhi : 2*weight q < Fintype.card W) :
    16 ≤ B.ker.index := by
  classical
  let r := transform q (0 : W →+ Bit)
  let N : Int := Fintype.card W
  have he := bias_eq q
  have hp : 0 < r := by dsimp [r]; omega
  have hsmall : 2*r < N := by dsimp [r,N]; omega
  obtain ⟨j,hj⟩ := bias_power n hn q ⟨B,hB⟩ hp
  change r = _ at hj
  have hn' : N = (2:Int)^n := by dsimp [N]; exact_mod_cast hn
  have h4 : 4*r ≤ N := by
    have H : j+2 ≤ n := by
      by_contra! h
      have H : (2:Int)^n ≤ (2:Int)^(j+1) := pow_le_pow_right₀ (by decide) (by omega)
      rw [pow_succ,← hj,← hn'] at H
      omega
    have H : (2:Int)^(j+2) ≤ (2:Int)^n := pow_le_pow_right₀ (by decide) H
    rw [pow_add,← hj,← hn'] at H
    linarith only [H]
  have hidx := bias_index_identity q B hB hp
  change (B.ker.index : Int) * r^2 = N^2 at hidx
  by_contra! h
  have he1 := mul_pos (show 0 < 16-(B.ker.index:Int) by omega) (pow_pos hp 2)
  have he2 := mul_nonneg (show 0 ≤ N-4*r by omega) (show 0 ≤ N+4*r by omega)
  nlinarith only [he1,he2,hidx]

abbrev Four := (Bit × Bit) × (Bit × Bit)

def coords (a b c d : W →+ Bit) : W →+ Four :=
  { toFun := fun x => ((a x,b x),(c x,d x))
    map_zero' := by simp
    map_add' := by simp }

/-- If the exceptional slice has strictly more than minimum weight
but still positive bias, its four pure-slice factors are independent. -/
theorem four_surj (n : Nat) (hn : Fintype.card W = 2^n)
    (q : W → Bit) (B : RankTwoPolar.Form W)
    (hB : ∀ x t, B t x = q (x+t)+q x+q t+q 0)
    (hlo : Fintype.card W < 4 * weight q) (hhi : 2*weight q < Fintype.card W)
    (a b c d : W →+ Bit)
    (hw : ∀ x t, B t x = a t*b x + b t*a x + (c t*d x + d t*c x)) :
    Function.Surjective (coords a b c d) := by
  classical
  let M := coords a b c d
  have hsub : M.ker ≤ B.ker := by
    intro x hx
    have hh : ((a x,b x),(c x,d x)) = ((0,0),(0,0)) := hx
    have h1 := congrArg (fun z : Four => z.1.1) hh
    have h2 := congrArg (fun z : Four => z.1.2) hh
    have h3 := congrArg (fun z : Four => z.2.1) hh
    have h4 := congrArg (fun z : Four => z.2.2) hh
    change B x = 0
    ext t
    change a x = 0 at h1
    change b x = 0 at h2
    change c x = 0 at h3
    change d x = 0 at h4
    rw [hw,h1,h2,h3,h4]
    simp
  have hdiv := AddSubgroup.index_dvd_of_le hsub
  have hi := exceptional_index n hn q B hB hlo hhi
  have hpos : 0 < M.ker.index := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have hil : 16 ≤ M.ker.index := hi.trans (Nat.le_of_dvd hpos hdiv)
  have hcard : Nat.card Four = 16 := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_prod,ZMod.card]
  have hge : Nat.card Four ≤ Nat.card M.range := by
    rw [← AddSubgroup.index_ker,hcard]
    exact hil
  exact AddMonoidHom.range_eq_top.mp (AddSubgroup.eq_top_of_le_card M.range hge)

#print axioms exceptional_index
#print axioms four_surj
end Zaremsky.CubicIndependent
