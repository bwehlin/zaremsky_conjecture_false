import ZaremskyQuinticSpectrum

namespace Zaremsky.QuinticRemainder
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuinticHyperplane Zaremsky.QuinticSpectrum
open Zaremsky.WalshNorm Zaremsky.TwoFlatObstruction

variable {F : Word → Int}
noncomputable section


def G (C : QuadraticShape F) (x : Word) : Int := F x-2*physical (flat C) x
def J (C : QuadraticShape F) (x : Word) : Int := -8*walsh (P C) x
def L (C : QuadraticShape F) (x : Word) : Int := 4096*G C x - J C x

theorem G0 (C : QuadraticShape F) (h0 : F FlatRemoval.origin=6) : G C FlatRemoval.origin=2 := by
  simp [G,h0,physical_origin]

theorem L0 (C : QuadraticShape F) (h0 : F FlatRemoval.origin=6) :
    L C FlatRemoval.origin=8192+8*QuinticSpectrum.bias C := by
  simp only [L,G0 C h0,J,walsh_origin]
  ring

theorem parity (C : QuadraticShape F) (hpar : ∀ a ∈ labels, F a%2=w a%2) :
    ∀ a ∈ labels, G C a%2=w a%2 := by
  intro a ha
  have h := hpar a ha
  unfold G
  omega

theorem decomp (C : QuadraticShape F) (a : Word) :
    4096*G C a = L C a+J C a := by simp [L]

theorem rawJ (C : QuadraticShape F) (a : Label) : walsh (J C) a.val = -131072*P C a.val := by
  unfold J
  rw [scale,walsh_involution _ _ a.property]
  ring

theorem positive (C : QuadraticShape F) (hpos : ∀ a ∈ labels, 0 ≤ walsh F a) :
    ∀ a ∈ labels, 0 ≤ walsh (L C) a := by
  classical
  have hcard : (Fintype.card C.H : Int) = 2048 := by exact_mod_cast C.hcard
  intro a ha
  let x : Label := ⟨a,ha⟩
  have hA := raw_indicator (flat C) 16 (by rw [hcard]; decide) x
  have hW : walsh (L C) a = 4096*(walsh F a-2*walsh (physical (flat C)) a)-walsh (J C) a := by
    unfold L G
    rw [walsh_sub _ _ _ ha,scale,walsh_sub _ _ _ ha,scale]
  change 0 ≤ walsh (L C) x.val
  change walsh (L C) x.val = 4096*(walsh F x.val-2*walsh (physical (flat C)) x.val)-walsh (J C) x.val at hW
  rw [hW,hA,rawJ]
  by_cases hx : x ∈ points (flat C)
  · obtain ⟨p,_,hp⟩ := Finset.mem_map.mp hx
    change point (flat C) p = x at hp
    rw [ite_eq_left hx,← hp,P_at]
    have h := C.hmask p
    unfold QuinticFlatObstructions.oddMask at h
    rw [← point_eq] at h
    have hh : C.q p = 0 ∨ C.q p=1 := by
      have h (b : Bit) : b=0 ∨ b=1 := by revert b; decide
      exact h _
    have hn := hpos _ (point (flat C) p).property
    rcases hh with hq|hq
    · rw [hq,show phase 0=1 by decide]
      omega
    · have ho : (walsh F (point (flat C) p).val / 64)%2=1 :=
        (ZMod.intCast_eq_intCast_iff' _ 1 2).mp (h.trans hq)
      rw [hq,show phase 1= -1 by decide]
      omega
  · rw [ite_eq_right hx,P_off C x hx]
    have h := hpos a ha
    change 0 ≤ 4096*(walsh F a-2*0)- -131072*0
    omega

theorem norm (C : QuadraticShape F) (h0 : F FlatRemoval.origin=6)
    (hpos : ∀ a ∈ labels, 0 ≤ walsh (L C) a) :
    rawNorm (G C) ≤ 98304+32*QuinticSpectrum.bias C := by
  classical
  have hP (a : Label) : |P C a.val| = if a ∈ points (flat C) then 1 else 0 := by
    by_cases h : a ∈ points (flat C)
    · obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
      change point (flat C) p = a at hp
      rw [ite_eq_left h,← hp,P_at]
      unfold phase
      split <;> decide
    · simp [P_off C a h,h]
  have hcard : (points (flat C)).card = 2048 := by
    simp only [points,Finset.card_map,Finset.card_univ]
    rw [C.hcard]
  have hnorm : (∑ a : Label, |walsh (J C) a.val|) = 268435456 := by
    simp only [rawJ,abs_mul,hP,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one]
    have hF : (Finset.univ.filter (fun a => a ∈ points (flat C))) = points (flat C) := by ext; simp
    rw [hF,hcard]
    decide
  have h (a : Label) : 4096 * |walsh (G C) a.val| ≤ walsh (L C) a.val + |walsh (J C) a.val| := by
    have he : walsh (L C) a.val = 4096*walsh (G C) a.val - walsh (J C) a.val := by
      unfold L
      rw [walsh_sub _ _ _ a.property,scale]
    have hh := abs_add_le (walsh (L C) a.val) (walsh (J C) a.val)
    rw [he,sub_add_cancel,abs_mul,abs_of_nonneg (show (0:Int)≤4096 by decide),
      ← he,abs_of_nonneg (hpos _ a.property)] at hh
    exact hh
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun a _ => h a)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,hnorm] at hsum
  have hm : (∑ a : Label, walsh (L C) a.val) = 16384*(8192+8*QuinticSpectrum.bias C) := by
    rw [sum_labels (walsh (L C))]
    change S labels (walsh (L C)) = _
    rw [total_raw_mass_diagonal]
    change 16384*L C FlatRemoval.origin = _
    rw [L0 C h0]
  rw [hm] at hsum
  change 4096*rawNorm (G C) ≤ _ at hsum
  omega

theorem J_bound (C : QuadraticShape F) (a : Label) :
    -(8*QuinticSpectrum.bias C) ≤ J C a.val ∧ J C a.val ≤ 8*QuinticSpectrum.bias C := by
  classical
  have h := walsh_square C a
  have hp := bias_pos C
  by_cases ha : a ∈ support C
  · rw [ite_eq_left ha] at h
    have he : (walsh (P C) a.val - QuinticSpectrum.bias C)*(walsh (P C) a.val+QuinticSpectrum.bias C)=0 := by
      linear_combination h
    rcases mul_eq_zero.mp he with h|h <;> unfold J <;> omega
  · rw [ite_eq_right ha] at h
    simp [J,eq_zero_of_pow_eq_zero h,hp.le]

theorem J_off (C : QuadraticShape F) (a : Label) (ha : a ∉ support C) : J C a.val = 0 := by
  have h := walsh_square C a
  rw [ite_eq_right ha] at h
  simp [J,eq_zero_of_pow_eq_zero h]

#print axioms positive
#print axioms norm
end
end Zaremsky.QuinticRemainder
