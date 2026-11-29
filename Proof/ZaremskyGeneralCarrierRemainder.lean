import ZaremskyGeneralCarrierSpectrum

namespace Zaremsky.GeneralCarrierRemainder
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.MaskChart Zaremsky.GeneralCarrierSpectrum Zaremsky.TwoFlatObstruction
open Zaremsky.WalshNorm

variable {F : Word→Int} {j : Int} {m : Nat}

noncomputable section

def G (C : Chart F (8*j) m 2) (x : Word) : Int := F x-2*physical (flat C) x
def J (C : Chart F (8*j) m 2) (x : Word) : Int := -j*walsh (P C) x
def L (C : Chart F (8*j) m 2) (x : Word) : Int := 4096*G C x-J C x

theorem G0 (C : Chart F (8*j) m 2) (h0 : F FlatRemoval.origin=6) :
    G C FlatRemoval.origin=2 := by simp [G,h0,physical_origin]

theorem L0 (C : Chart F (8*j) m 2) (h0 : F FlatRemoval.origin=6) :
    L C FlatRemoval.origin=8192+j*GeneralCarrierSpectrum.bias C := by
  simp only [L,G0 C h0,J,walsh_origin]
  ring

theorem parity (C : Chart F (8*j) m 2)
    (hpar : ∀ a∈labels,F a%2=w a%2) : ∀ a∈labels,G C a%2=w a%2 := by
  intro a ha
  have h := hpar a ha
  unfold G
  omega

theorem decomp (C : Chart F (8*j) m 2) (a : Word) :
    4096*G C a=L C a+J C a := by simp [L]

theorem rawJ (C : Chart F (8*j) m 2) (a : Label) :
    walsh (J C) a.val = -(16384*j)*P C a.val := by
  unfold J
  rw [scale,walsh_involution _ _ a.property]
  ring

theorem positive (C : Chart F (8*j) m 2) (hj : 0<j) (hm : j*(m:Int)=4096)
    (hpos : ∀ a∈labels,0≤walsh F a) : ∀ a∈labels,0≤walsh (L C) a := by
  classical
  have hcard : (Fintype.card C.H : Int)=4*m := by
    have h : Fintype.card C.H=4*m := C.card
    exact_mod_cast h
  intro a ha
  let x : Label := ⟨a,ha⟩
  have hA := raw_indicator (flat C) (2*j) (by rw [hcard]; linear_combination 8*hm) x
  have hW : walsh (L C) a=4096*(walsh F a-2*walsh (physical (flat C)) a)-walsh (J C) a := by
    unfold L G
    rw [walsh_sub _ _ _ ha,scale,walsh_sub _ _ _ ha,scale]
  change 0≤walsh (L C) x.val
  change walsh (L C) x.val=4096*(walsh F x.val-2*walsh (physical (flat C)) x.val)-walsh (J C) x.val at hW
  rw [hW,hA,rawJ]
  by_cases hx : x∈points (flat C)
  · obtain ⟨p,_,hp⟩ := Finset.mem_map.mp hx
    change point (flat C) p=x at hp
    rw [ite_eq_left hx,←hp,P_at]
    have hn := hpos _ (point (flat C) p).property
    have hh : C.q p=0 ∨ C.q p=1 := (by decide : ∀ b : Bit,b=0 ∨ b=1) _
    rcases hh with h|h
    · rw [h,show phase 0=1 by decide]
      linarith
    · have h' := C.eval p
      rw [h] at h'
      have hc := MaskChart.cost F (8*j) (by omega) hpos _ h'
      rw [←point_eq] at hc
      rw [h,show phase 1= -1 by decide]
      linarith
  · rw [ite_eq_right hx,P_off C x hx]
    have h := hpos a ha
    exact (by change 0≤4096*(walsh F a-2*0)- -(16384*j)*0; linarith)

theorem norm (C : Chart F (8*j) m 2) (hj : 0<j) (hm : j*(m:Int)=4096)
    (h0 : F FlatRemoval.origin=6)
    (hpos : ∀ a∈labels,0≤walsh (L C) a) :
    rawNorm (G C)≤98304+4*(j*GeneralCarrierSpectrum.bias C) := by
  classical
  have hP (a : Label) : |P C a.val|=if a∈points (flat C) then 1 else 0 := by
    by_cases h : a∈points (flat C)
    · obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
      change point (flat C) p=a at hp
      rw [ite_eq_left h,←hp,P_at]
      unfold phase
      split <;> decide
    · simp [P_off C a h,h]
  have hcard : (points (flat C)).card=4*m := by
    simp only [points,Finset.card_map,Finset.card_univ]
    exact C.card
  have hnorm : (∑ a : Label, |walsh (J C) a.val|)=268435456 := by
    simp only [rawJ,abs_mul,abs_neg,abs_of_nonneg (show 0≤16384*j by positivity),
      hP,←Finset.mul_sum,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hF : (Finset.univ.filter (fun a => a∈points (flat C)))=points (flat C) := by ext; simp
    rw [hF,hcard]
    push_cast
    linear_combination 65536*hm
  have h (a : Label) : 4096*|walsh (G C) a.val|≤walsh (L C) a.val+|walsh (J C) a.val| := by
    have he : walsh (L C) a.val=4096*walsh (G C) a.val-walsh (J C) a.val := by
      unfold L
      rw [walsh_sub _ _ _ a.property,scale]
    have hh := abs_add_le (walsh (L C) a.val) (walsh (J C) a.val)
    rw [he,sub_add_cancel,abs_mul,abs_of_nonneg (show (0:Int)≤4096 by decide),
      ←he,abs_of_nonneg (hpos _ a.property)] at hh
    exact hh
  have hs := Finset.sum_le_sum (s:=(Finset.univ : Finset Label)) (fun a _ => h a)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,hnorm] at hs
  have hM : (∑ a : Label, walsh (L C) a.val)=16384*(8192+j*GeneralCarrierSpectrum.bias C) := by
    rw [sum_labels (walsh (L C))]
    change S labels (walsh (L C))=_
    rw [total_raw_mass_diagonal]
    change 16384*L C FlatRemoval.origin=_
    rw [L0 C h0]
  rw [hM] at hs
  change 4096*rawNorm (G C)≤_ at hs
  omega

theorem J_bound (C : Chart F (8*j) m 2) (hj : 0<j) (hq : QuadraticPolar.hasPolar C.q)
    (a : Label) : -(j*GeneralCarrierSpectrum.bias C)≤J C a.val ∧
      J C a.val≤j*GeneralCarrierSpectrum.bias C := by
  classical
  have h := walsh_square C hq a
  have hp := bias_pos C
  by_cases ha : a∈support C
  · rw [ite_eq_left ha] at h
    have he : (walsh (P C) a.val-GeneralCarrierSpectrum.bias C)*
        (walsh (P C) a.val+GeneralCarrierSpectrum.bias C)=0 := by linear_combination h
    rcases mul_eq_zero.mp he with h|h
    · have he := sub_eq_zero.mp h
      unfold J
      rw [he,neg_mul]
      have hh : 0≤j*GeneralCarrierSpectrum.bias C := mul_nonneg hj.le hp.le
      omega
    · have he : walsh (P C) a.val= -GeneralCarrierSpectrum.bias C := eq_neg_of_add_eq_zero_left h
      unfold J
      rw [he,neg_mul,mul_neg,neg_neg]
      have hh : 0≤j*GeneralCarrierSpectrum.bias C := mul_nonneg hj.le hp.le
      omega
  · rw [ite_eq_right ha] at h
    have hh : 0≤j*GeneralCarrierSpectrum.bias C := mul_nonneg hj.le hp.le
    simp [J,eq_zero_of_pow_eq_zero h,hh]

theorem J_off (C : Chart F (8*j) m 2) (hq : QuadraticPolar.hasPolar C.q)
    (a : Label) (ha : a∉support C) : J C a.val=0 := by
  have h := walsh_square C hq a
  rw [ite_eq_right ha] at h
  simp [J,eq_zero_of_pow_eq_zero h]

#print axioms positive
#print axioms norm
end
end Zaremsky.GeneralCarrierRemainder
