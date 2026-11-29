import ZaremskyMaskCorrection
import ZaremskyRecoveryCandidate

namespace Zaremsky.LargeBias
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.TailContainer Zaremsky.QuadraticMaskSpectrum Zaremsky.MaskCorrection

theorem largest_bias_impossible (F : Word → Int) (Q : Quad 14)
    (h0 : F FlatRemoval.origin = 6)
    (hpar : ∀ x ∈ labels, F x % 2 = w x % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ x ∈ labels, 0 ≤ walsh F x)
    (hscale : ∀ x ∈ labels, walsh F x % 8 = 0)
    (hQ : ∀ x ∈ labels, (walsh F x / 8) % 2 = Q.eval x % 2)
    (hbias : rawBias Q = 8192) : False := by
  classical
  let q : V → Bit := fun v => (Q.eval (QuadraticPolar.bitsWord v) : Bit)
  obtain ⟨B,hB⟩ := QuadraticPolar.quad_hasPolar Q
  let o : Label := ⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩
  have hO := walsh_from_polar Q o
  change rawBias Q = QuadraticWalsh.transform q (probe full FlatRemoval.origin) at hO
  rw [zero_probe] at hO
  have hBias : QuadraticWalsh.transform q 0 = 8192 := hO.symm.trans hbias
  have hpos' : 0 < QuadraticWalsh.transform q 0 := by rw [hBias]; decide
  have h := QuadraticWalsh.square_dichotomy q B hB hpos' (0 : V →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,if_true,hBias] at h
  have hV : Fintype.card V = 16384 := by rw [Fintype.card_pi_const,ZMod.card]; decide
  rw [hV] at h
  have hR : (QuadraticWalsh.radical B).card = 4096 := by omega
  letI : Fintype B.ker := Fintype.ofFinite _
  have hP : Fintype.card B.ker = 4096 := by
    have e : Fintype.card B.ker = (QuadraticWalsh.radical B).card := by
      rw [Fintype.card_subtype]
      congr 1
    exact e.trans hR
  have hm : ∃ v : V, q v = 1 := by
    by_cases hh : ∃ v : V, q v = 1
    · exact hh
    exfalso
    have hz (v : V) : q v = 0 := by
      have he : ∀ b : Bit, b ≠ 1 → b = 0 := by decide
      exact he _ (fun h => hh ⟨v,h⟩)
    have hi : QuadraticWalsh.transform q 0 = 16384 := by
      unfold QuadraticWalsh.transform
      simp [hz,phase,hV,nsmul_eq_mul]
    omega
  obtain ⟨v,hv⟩ := hm
  let A : IndexedFlat B.ker :=
    ⟨encode v,fun p => encode p.val,encode_zero,
      fun p r => encode_add p.val r.val,fun _ _ he => Subtype.ext (encode_inj he)⟩
  have hpoint (p : B.ker) : point A p = encode (v+p.val) := by
    apply Subtype.ext
    exact (encode_add v p.val).symm
  have he (p : B.ker) : q (v+p.val) = 1 := by
    have he := QuadraticWalsh.radical_phase_trivial q B hB hpos'
    have hker : B p.val = 0 := p.property
    have hp : p.val ∈ QuadraticWalsh.radical B := by simp [QuadraticWalsh.radical,hker]
    have hf : B p.val v = q (v+p.val)+q v+q p.val+q 0 := hB v p.val
    rw [hker,AddMonoidHom.zero_apply,hv,he _ hp] at hf
    have hb : ∀ a b : Bit, 0 = a+1+b+b → a=1 := by decide
    exact hb _ _ hf
  have hcover (p : B.ker) : 8 ≤ walsh F (point A p).val := by
    have h := he p
    have hq : (Q.eval (point A p).val : Bit) = 1 := by rw [hpoint]; exact h
    have hp := (point A p).property
    have hs := hscale _ hp
    have hl := hpos _ hp
    have hh := hQ _ hp
    have hm' : Q.eval (point A p).val % 2 = 1 := by
      have hphase := phase_odd (Q.eval (point A p).val)
      rw [hq,show phase (1:Bit) = -1 by decide] at hphase
      split at hphase <;> omega
    omega
  have hinj : Function.Injective (point A) := by
    intro p r h
    rw [hpoint,hpoint] at h
    exact Subtype.ext (add_left_cancel (encode_inj h))
  have hdom (a : Word) (ha : a ∈ labels) :
      walsh (physical A) a ≤ walsh F a := by
    rw [raw_baseline A 8 (by rw [hP]; decide) a ha]
    by_cases h : ∃ p, a = (point A p).val
    · obtain ⟨p,hp⟩ := h
      rw [Finset.sum_eq_single p]
      · rw [if_pos hp,hp]
        exact hcover p
      · intro r _ hr
        exact if_neg (fun h => hr (hinj (Subtype.ext (h.symm.trans hp))))
      · simp
    · have h' (p : B.ker) : a ≠ (point A p).val := fun he => h ⟨p,he⟩
      simpa only [h',if_false,Finset.sum_const_zero] using hpos a ha
  have h' := RecoveryCandidate.dominated_flat_small A F h0 hpar hcap hdom
  omega

#print axioms largest_bias_impossible
end Zaremsky.LargeBias
