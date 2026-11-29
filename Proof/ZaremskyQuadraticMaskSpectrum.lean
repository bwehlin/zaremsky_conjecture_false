import ZaremskyQuadraticPolar
import Mathlib.Data.Nat.Prime.Basic

namespace Zaremsky.QuadraticMaskSpectrum
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer

theorem encode_surj : Function.Surjective encode := by
  intro a
  have ha := mem_words_length a.property
  let v (i : Fin 14) : Bit := toBit (a.val[i.val]'(by rw [ha]; exact i.isLt))
  refine ⟨v, Subtype.ext ?_⟩
  have h (b : Bool) : encodeBool (toBit b) = b := by cases b <;> decide
  change List.ofFn (fun i => encodeBool (v i)) = a.val
  apply List.ext_getElem
  · simp [ha]
  · intro i hi hj
    rw [List.getElem_ofFn]
    exact h _

noncomputable def wordEquiv : V ≃ Label := Equiv.ofBijective encode ⟨encode_inj,encode_surj⟩

def maskPhase (Q : Quad 14) (x : Word) : Int := phase (Q.eval x : Bit)

private theorem phase_chi (x : Word) (v : V) :
    phase (probe full x v) = χ x (encode v).val := by
  change phase (toBit (dot x (encode v).val)) = sgn (dot x (encode v).val)
  cases dot x (encode v).val <;> decide

theorem walsh_from_polar (Q : Quad 14) (a : Label) :
    walsh (maskPhase Q) a.val =
      QuadraticWalsh.transform (fun v : V => (Q.eval (QuadraticPolar.bitsWord v) : Bit)) (probe full a.val) := by
  change (labels.map (fun x => maskPhase Q x * χ a.val x)).sum = _
  rw [← sum_labels (fun x => maskPhase Q x * χ a.val x)]
  unfold QuadraticWalsh.transform
  symm
  apply Fintype.sum_equiv wordEquiv
  intro x
  change phase ((Q.eval (encode x).val : Bit) + probe full a.val x) =
    phase (Q.eval (encode x).val : Bit) * χ a.val (encode x).val
  have h : ∀ a b : Bit, phase (a+b) = phase a * phase b := by decide
  rw [h,phase_chi]

theorem zero_probe : probe full FlatRemoval.origin = 0 := by
  ext v
  apply (show Function.Injective phase by
    change ∀ a b : Bit, phase a = phase b → a=b
    decide)
  change phase (probe full FlatRemoval.origin v) = phase 0
  rw [phase_chi,chi_symm,FlatRemoval.chi_origin]
  rfl

theorem phase_odd (a : Int) : phase (a : Bit) = if a % 2 = 1 then -1 else 1 := by
  unfold phase
  have h : ((a : Bit) = 0) ↔ a % 2 = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero]
    rfl
  by_cases hz : a % 2 = 0
  · simp [hz,h.mpr hz]
  · have hh : a % 2 = 1 := by omega
    have hn : (a : Bit) ≠ 0 := fun hf => hz (h.mp hf)
    simp [hh,hn]

theorem zero_bias (Q : Quad 14) :
    walsh (maskPhase Q) FlatRemoval.origin =
      16384 - 2 * ((Finset.univ.filter (fun x : Label => Q.eval x.val % 2 = 1)).card : Int) := by
  change (labels.map (fun x => maskPhase Q x * χ FlatRemoval.origin x)).sum = _
  rw [← sum_labels (fun x => maskPhase Q x * χ FlatRemoval.origin x)]
  have he (x : Label) :
      maskPhase Q x.val * χ FlatRemoval.origin x.val =
          1 - 2*(if Q.eval x.val % 2 = 1 then 1 else 0) := by
    unfold maskPhase
    rw [chi_symm,FlatRemoval.chi_origin,mul_one,phase_odd]
    split <;> decide
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one,TailProjection.nat_card_label]
  rfl

/-- The actual Walsh spectrum of the triangular quadratic mask is
zero or has the same squared amplitude as its positive zero bias. -/
theorem mask_three_level (Q : Quad 14) (hp : 0 < walsh (maskPhase Q) FlatRemoval.origin) :
    ∃ B : V →+ (V →+ Bit),
      (∀ x t, B t x = (Q.eval (QuadraticPolar.bitsWord (x+t)) : Bit) +
        (Q.eval (QuadraticPolar.bitsWord x) : Bit) + (Q.eval (QuadraticPolar.bitsWord t) : Bit) +
        (Q.eval (QuadraticPolar.bitsWord (0:V)) : Bit)) ∧
      ∀ a : Label, walsh (maskPhase Q) a.val ^ 2 =
        if ∀ t ∈ QuadraticWalsh.radical B, probe full a.val t = 0
          then walsh (maskPhase Q) FlatRemoval.origin ^ 2 else 0 := by
  classical
  let q : V → Bit := fun v => (Q.eval (QuadraticPolar.bitsWord v) : Bit)
  obtain ⟨B,hB⟩ := QuadraticPolar.quad_hasPolar Q
  refine ⟨B,hB,?_⟩
  let o : Label := ⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩
  have hO := walsh_from_polar Q o
  change walsh (maskPhase Q) FlatRemoval.origin = QuadraticWalsh.transform q (probe full FlatRemoval.origin) at hO
  rw [zero_probe] at hO
  have hpos : 0 < QuadraticWalsh.transform q 0 := hO ▸ hp
  have ht0 := QuadraticWalsh.square_dichotomy q B hB hpos (0 : V →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true] at ht0
  intro a
  rw [walsh_from_polar Q a,hO,QuadraticWalsh.square_dichotomy q B hB hpos,ht0]
  by_cases h : ∀ t ∈ QuadraticWalsh.radical B, probe full a.val t = 0 <;> simp [h]

#print axioms mask_three_level
end Zaremsky.QuadraticMaskSpectrum

namespace Zaremsky.QuadraticMaskSpectrum
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline

noncomputable def support (Q : Quad 14) : Finset Label :=
  Finset.univ.filter (fun a => walsh (maskPhase Q) a.val ≠ 0)

theorem support_energy (Q : Quad 14) (hp : 0 < walsh (maskPhase Q) FlatRemoval.origin) :
    ((support Q).card : Int) * walsh (maskPhase Q) FlatRemoval.origin ^ 2 = 268435456 := by
  classical
  obtain ⟨B,_,hB⟩ := mask_three_level Q hp
  have ht (a : Label) : walsh (maskPhase Q) a.val ^ 2 =
      if a ∈ support Q then walsh (maskPhase Q) FlatRemoval.origin ^ 2 else 0 := by
    have hh := hB a
    by_cases h : ∀ t ∈ QuadraticWalsh.radical B, probe TailContainer.full a.val t = 0
    · rw [ite_eq_left h] at hh
      have ha : walsh (maskPhase Q) a.val ≠ 0 := by
        intro hz
        rw [hz,zero_pow (by decide)] at hh
        exact (ne_of_gt (pow_pos hp 2)) hh.symm
      simpa [support,ha] using hh
    · rw [ite_eq_right h] at hh
      have ha := eq_zero_of_pow_eq_zero hh
      simp [support,ha]
  have hsq (a : Label) : maskPhase Q a.val ^ 2 = 1 := by
    unfold maskPhase
    rw [phase_odd]
    split <;> decide
  have h := raw_parseval (maskPhase Q)
  change S labels (fun a => walsh (maskPhase Q) a * walsh (maskPhase Q) a) =
    16384 * S labels (fun a => maskPhase Q a * maskPhase Q a) at h
  change ((labels.map _).sum) = 16384 * ((labels.map _).sum) at h
  rw [← sum_labels (fun a => walsh (maskPhase Q) a * walsh (maskPhase Q) a),
    ← sum_labels (fun a => maskPhase Q a * maskPhase Q a)] at h
  simp only [← pow_two,ht,hsq,← Finset.sum_filter,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,TailProjection.nat_card_label,mul_one] at h
  have he : Finset.univ.filter (fun a => a ∈ support Q) = support Q := by ext; simp
  rwa [he] at h

/-- The table is only scalar arithmetic on possible powers of two. -/
theorem bias_range (Q : Quad 14) (hp : 0 < walsh (maskPhase Q) FlatRemoval.origin)
    (hcap : walsh (maskPhase Q) FlatRemoval.origin ≤ 8192) :
    let s := walsh (maskPhase Q) FlatRemoval.origin
    s ≤ 512 ∨ s = 1024 ∨ s = 2048 ∨ s = 4096 ∨ s = 8192 := by
  let s := walsh (maskPhase Q) FlatRemoval.origin
  have e := support_energy Q hp
  change ((support Q).card:Int)*s^2 = 268435456 at e
  have e' : (support Q).card*s.toNat^2 = 2^28 := by
    exact_mod_cast (show (((support Q).card : Nat):Int) * ((s.toNat:Nat):Int)^2 = (2:Int)^28 by
      rw [Int.toNat_of_nonneg hp.le]
      exact e)
  have hd : s.toNat ∣ (2:Nat)^28 := by
    refine ⟨(support Q).card*s.toNat,?_⟩
    rw [← e']
    ring
  obtain ⟨j,hj,hj'⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd
  have hs : s = (2:Int)^j := by
    have h : (s.toNat:Int) = ((2^j:Nat):Int) := congrArg (fun z : Nat => (z:Int)) hj'
    rw [Int.toNat_of_nonneg (show 0 ≤ s from hp.le),Nat.cast_pow,Nat.cast_ofNat] at h
    exact h
  change s ≤ 512 ∨ s = 1024 ∨ s = 2048 ∨ s = 4096 ∨ s = 8192
  have hcap' : s ≤ 8192 := hcap
  rw [hs] at hcap' ⊢
  have hj13 : j ≤ 13 := by
    by_cases h : j ≤ 13
    · exact h
    have H : (2:Int)^14 ≤ (2:Int)^j := pow_le_pow_right₀ (by decide) (by omega)
    norm_num at H
    omega
  by_cases h : j ≤ 9
  · left
    have H : (2:Int)^j ≤ (2:Int)^9 := pow_le_pow_right₀ (by decide) h
    simpa using H
  · have H : j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases H with h | h | h | h <;> norm_num [h]

#print axioms support_energy
#print axioms bias_range
end Zaremsky.QuadraticMaskSpectrum
