import ZaremskyHyperplaneCarrier

namespace Zaremsky.CarrierSpectrum
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.HyperplaneCarrier Zaremsky.QuadraticWalsh Zaremsky.QuadraticWeight
open Zaremsky.WalshNorm Zaremsky.TwoFlatObstruction

variable {F : Word → Int}
noncomputable section
local instance (C : Carrier F) : Fintype C.H := Fintype.ofFinite _

def flat (C : Carrier F) : IndexedFlat C.H :=
  ⟨encode C.b,fun x => encode x.val,encode_zero,fun x y => encode_add x.val y.val,
    fun _ _ h => Subtype.ext (encode_inj h)⟩

theorem point_eq (C : Carrier F) (p : C.H) : point (flat C) p = encode (C.b+p.val) :=
  Subtype.ext (encode_add C.b p.val).symm

noncomputable def P (C : Carrier F) (x : Word) : Int :=
  ∑ p : C.H, if x = (point (flat C) p).val then phase (C.q p) else 0

theorem P_at (C : Carrier F) (p : C.H) :
    P C (point (flat C) p).val = phase (C.q p) := by
  classical
  unfold P
  rw [Finset.sum_eq_single p]
  · rw [ite_eq_left rfl]
  · intro p' _ h
    exact ite_eq_right (fun h' => h ((point_inj _ (Subtype.ext h')).symm))
  · simp

theorem P_off (C : Carrier F) (a : Label) (h : a ∉ points (flat C)) : P C a.val = 0 := by
  classical
  have he (p : C.H) : a.val ≠ (point (flat C) p).val := fun ha =>
    h (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,Subtype.ext ha.symm⟩)
  simp [P,he]

theorem P_walsh (C : Carrier F) (x : Word) :
    walsh (P C) x = χ x (encode C.b).val * transform C.q (probe (flat C) x) := by
  have h (p : C.H) :
      phase (C.q p) * χ x (point (flat C) p).val =
        χ x (encode C.b).val * phase (C.q p+probe (flat C) x p) := by
    have hm (z y : Bit) : phase (z+y) = phase z * phase y := by revert z y; decide
    have hval (b : Bool) : phase (toBit b) = sgn b := by cases b <;> decide
    have hp : phase (probe (flat C) x p) = χ x (encode p.val).val := hval _
    have he : χ x (point (flat C) p).val = χ x (encode C.b).val * χ x (encode p.val).val := by
      change χ x (xorWord (encode C.b).val (encode p.val).val) = _
      rw [chi_symm,chi_xorWord _ _ _ ((mem_words_length (encode C.b).property).trans
        (mem_words_length (encode p.val).property).symm),chi_symm (encode C.b).val x,
        chi_symm (encode p.val).val x]
    rw [hm,he,hp]
    ring
  calc
    walsh (P C) x = ∑ p : C.H, phase (C.q p) * χ x (point (flat C) p).val := by
      rw [walsh_sum]
      simp only [P,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      rw [← walsh_sum (fun y => if y = (point (flat C) p).val then phase (C.q p) else 0)]
      exact walsh_spike _ (point (flat C) p).property _ _
    _ = _ := by simp only [h,QuadraticWalsh.transform,Finset.mul_sum]

def bias (C : Carrier F) : Int := transform C.q 0

theorem bias_pos (C : Carrier F) : 0 < bias C := by
  have h := bias_eq C.q
  have hc : Fintype.card C.H = 8192 := by rw [← Nat.card_eq_fintype_card,C.hcard]
  have hh : weight C.q < 4096 := C.hweight
  unfold bias
  omega

theorem walsh_origin (C : Carrier F) : walsh (P C) FlatRemoval.origin = bias C := by
  rw [P_walsh,chi_symm,FlatRemoval.chi_origin,one_mul]
  have h : probe (flat C) FlatRemoval.origin = 0 := by
    ext p
    apply (show Function.Injective phase by decide)
    have hval (b : Bool) : phase (toBit b)=sgn b := by cases b <;> decide
    have h := hval (dot FlatRemoval.origin (encode p.val).val)
    change phase (probe (flat C) FlatRemoval.origin p) = χ FlatRemoval.origin (encode p.val).val at h
    rw [chi_symm,FlatRemoval.chi_origin] at h
    exact h
  rw [h]
  rfl

def support (C : Carrier F) : Finset Label :=
  Finset.univ.filter (fun a => walsh (P C) a.val ≠ 0)

theorem walsh_square (C : Carrier F) (a : Label) :
    walsh (P C) a.val ^ 2 = if a ∈ support C then bias C ^ 2 else 0 := by
  classical
  obtain ⟨B,hB⟩ := C.hquad
  have h0 := square_dichotomy C.q B hB (bias_pos C) (0 : C.H →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true] at h0
  have h := square_dichotomy C.q B hB (bias_pos C) (probe (flat C) a.val)
  have hχ : χ a.val (encode C.b).val ^ 2 = 1 := by
    rcases chi_cases a.val (encode C.b).val with hh|hh <;> rw [hh] <;> decide
  rw [P_walsh,mul_pow,hχ,one_mul,h,← h0]
  have hh : bias C ^ 2 ≠ 0 := ne_of_gt (pow_pos (bias_pos C) 2)
  by_cases hb : ∀ t ∈ radical B, (probe (flat C) a.val) t = 0
  · have hs : a ∈ support C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,fun hz => ?_⟩
      rw [ite_eq_left hb] at h
      have he : walsh (P C) a.val ^ 2 = bias C ^ 2 := by
        rw [P_walsh,mul_pow,hχ,one_mul,h,← h0]
        rfl
      rw [hz,zero_pow (by decide)] at he
      exact hh he.symm
    rw [ite_eq_left hs,ite_eq_left hb]
    rfl
  · have hs : a ∉ support C := by
      rw [ite_eq_right hb] at h
      have he : walsh (P C) a.val ^ 2 = 0 := by rw [P_walsh,mul_pow,hχ,one_mul,h]
      simp [support,eq_zero_of_pow_eq_zero he]
    rw [ite_eq_right hs,ite_eq_right hb]

theorem support_energy (C : Carrier F) :
    ((support C).card : Int) * bias C ^ 2 = 134217728 := by
  classical
  have hP (a : Label) : P C a.val ^ 2 = if a ∈ points (flat C) then 1 else 0 := by
    by_cases h : a ∈ points (flat C)
    · obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
      change point (flat C) p = a at hp
      rw [ite_eq_left h,← hp,P_at]
      unfold phase
      split <;> decide
    · rw [P_off C a h,ite_eq_right h,zero_pow (by decide)]
  have H (S : Finset Label) : (Finset.univ.filter (fun a => a ∈ S)) = S := by ext; simp
  have hc : (points (flat C)).card = 8192 := by
    simp only [points,Finset.card_map,Finset.card_univ]
    rw [← Nat.card_eq_fintype_card,C.hcard]
  have h := raw_parseval (P C)
  change S labels (fun a => walsh (P C) a * walsh (P C) a) =
    16384 * S labels (fun a => P C a * P C a) at h
  change ((labels.map _).sum) = 16384 * ((labels.map _).sum) at h
  rw [← sum_labels (fun a => walsh (P C) a * walsh (P C) a),← sum_labels (fun a => P C a * P C a)] at h
  simp only [← pow_two,walsh_square,hP,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,H,hc,mul_one] at h
  exact h

#print axioms support_energy
end
end Zaremsky.CarrierSpectrum
