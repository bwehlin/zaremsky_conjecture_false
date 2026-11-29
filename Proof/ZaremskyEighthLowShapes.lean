import ZaremskyEighthMask

namespace Zaremsky.EighthLowShapes
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.QuadraticWalsh Zaremsky.MaskChart
open Zaremsky.GeneralCarrierSpectrum Zaremsky.ThirtyTwoReduction Zaremsky.TwoFlatObstruction

set_option maxRecDepth 4096
noncomputable section

/-- Each surviving quadratic carrier at denominator eight has exactly
one of three Walsh biases. The rank-two endpoint can be paid for as
an ordinary sixteen-point flat. -/
theorem biases {F : Word→Int} (C : Chart F (8*256) 16 2)
    (hq : QuadraticPolar.hasPolar C.q) :
    GeneralCarrierSpectrum.bias C=8 ∨ GeneralCarrierSpectrum.bias C=16 ∨ GeneralCarrierSpectrum.bias C=32 := by
  let b := GeneralCarrierSpectrum.bias C
  have hb : 0<b := bias_pos C
  have hcard : Fintype.card C.H=2^6 := C.card
  obtain ⟨n,hn⟩ := bias_power 6 hcard C.q hq hb
  change b=(2:Int)^n at hn
  have hb' := bias_eq C.q
  change b=_ at hb'
  rw [hcard] at hb'
  have hl := C.hweight.1
  have hBound : b≤32 := by omega
  have hn' : n≤5 := by
    by_cases h : n≤5
    · exact h
    exfalso
    have H : (2:Int)^6≤(2:Int)^n := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hn] at H
    norm_num at H
    omega
  have hMin : 3≤n := by
    by_cases h : 3≤n
    · exact h
    exfalso
    have H : (2:Int)^n≤(2:Int)^2 := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hn] at H
    norm_num at H
    have hE := support_energy C hq
    have hC := Finset.card_le_univ (support C)
    rw [TailProjection.nat_card_label] at hC
    change ((support C).card:Int)*b^2=1048576 at hE
    have hB : b^2≤16 := by nlinarith [mul_nonneg (show 0≤4-b by omega) (show 0≤4+b by omega)]
    have hP := mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg (support C).card)
    omega
  have H : n=3 ∨ n=4 ∨ n=5 := by omega
  rcases H with h|h|h <;> rw [h] at hn <;> norm_num at hn
  · exact Or.inl hn
  · exact Or.inr (Or.inl hn)
  · exact Or.inr (Or.inr hn)

local instance {H U : Type} [AddCommGroup H] [AddCommGroup U] [Fintype H]
    (A : H→+U) : Fintype A.ker := Fintype.ofFinite _

theorem maximum_flat {F : Word→Int} (C : Chart F (8*256) 16 2)
    (hq : QuadraticPolar.hasPolar C.q) (hb : GeneralCarrierSpectrum.bias C=32)
    (hpos : ∀ a∈labels,0≤walsh F a) : Nonempty (FlatWitness F 16) := by
  classical
  obtain ⟨B,hB⟩ := hq
  have hm : 4*weight C.q=Fintype.card C.H := by
    have H := bias_eq C.q
    change GeneralCarrierSpectrum.bias C=_ at H
    rw [hb,C.card] at H
    rw [C.card]
    norm_num at H ⊢
    omega
  obtain ⟨a,_,ha,hidx⟩ := min_coset C.q B hB hm
  let A := MaskFlatExclusion.flat C B a
  have hc : Nat.card B.ker=16 := by
    have h := B.ker.card_mul_index
    rw [hidx,Nat.card_eq_fintype_card (α:=C.H),C.card] at h
    change Nat.card B.ker*4=64 at h
    omega
  have hdom (w : Word) (hw : w∈labels) : walsh (physical A) w≤walsh F w := by
    let l : Label := ⟨w,hw⟩
    change walsh (physical A) l.val≤walsh F l.val
    rw [raw_indicator A 2048 (by rw [←Nat.card_eq_fintype_card,hc]; decide)]
    by_cases hl : l∈points A
    · rw [ite_eq_left hl]
      obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj l
      rw [←hv] at hl ⊢
      obtain ⟨y,hy,hby⟩ := (MaskFlatExclusion.mem_flat C B a v).mp hl
      have h : y-a∈B.ker := by change B (y-a)=0; rw [map_sub,hby,sub_self]
      rw [←hy]
      apply MaskChart.cost F 2048 (by decide) hpos
      change mask F (8*256) (C.b+C.incl y)=1
      rw [C.eval]
      exact (ha y).mpr h
    · rw [ite_eq_right hl]
      exact hpos w hw
  exact ⟨{H:=B.ker,A:=A,card:=hc,dominates:=hdom}⟩

/-- The strict-weight denominator-eight branch is reduced to three
precise configurations: a sixteen-point flat and two smaller quadratic
biases. All two-flat branches are ruled out. -/
theorem strict_shapes (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) (hW : weight (mask F 2048)<32) :
    (∀ a∈labels,walsh F a%4096=0) ∨
    Nonempty (FlatWitness F 16) ∨
    ∃ C : Chart F (8*256) 16 2, QuadraticPolar.hasPolar C.q ∧
       (GeneralCarrierSpectrum.bias C=8 ∨ GeneralCarrierSpectrum.bias C=16) := by
  rcases EighthMask.candidate F h0 hpar hcap hpos with h|⟨hd,hm,_,_⟩
  · exact Or.inl h
  right
  let C : Chart F (8*256) 16 10 := {
    H := V
    incl := AddMonoidHom.id V
    injective := Function.injective_id
    b := 0
    q := mask F 2048
    card := by rw [←Nat.card_eq_fintype_card,AffineFibers.ambient_card]; decide
    degree := hd
    hweight := ⟨hm,hW⟩
    eval := fun x => by simp
    off := fun x h => (h ⟨x,by simp⟩).elim }
  rcases quadratic_or_flat (k:=8*256) (m:=16) (by decide) (by decide) h0 hpar hpos
    10 (by decide) C with h|⟨D,hq⟩
  · exact Or.inl h
  rcases biases D hq with hb|hb|hb
  · exact Or.inr ⟨D,hq,Or.inl hb⟩
  · exact Or.inr ⟨D,hq,Or.inr hb⟩
  · exact Or.inl (maximum_flat D hq hb hpos)

#print axioms strict_shapes
end
end Zaremsky.EighthLowShapes
