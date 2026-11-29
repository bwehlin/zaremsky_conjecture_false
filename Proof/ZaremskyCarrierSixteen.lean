import ZaremskyExcludeFive
import ZaremskyHyperplaneCorrection
import ZaremskySixteenMask

namespace Zaremsky.CarrierSixteen
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.QuadraticWalsh Zaremsky.MaskChart
open Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.TwoFlatObstruction Zaremsky.TailProjection Zaremsky.ResidualSamples

variable {F : Word→Int}
set_option maxRecDepth 4096
noncomputable section
theorem support_iff {k : Int} {m : Nat} (C : Chart F k m 2) (B : RankTwoPolar.Form C.H)
    (hB : ∀ x t, B t x = C.q (x+t) + C.q x + C.q t + C.q 0)
    (a : Label) :
    a ∈ support C ↔ (probe (flat C) a.val).comp B.ker.subtype = 0 := by
  classical
  have he : (∀ t ∈ radical B, probe (flat C) a.val t = 0) ↔
      (probe (flat C) a.val).comp B.ker.subtype = 0 := by
    constructor
    · intro h
      ext x
      exact h x.val (by simpa only [radical,Finset.mem_filter,Finset.mem_univ,true_and,AddMonoidHom.mem_ker] using x.property)
    · intro h x hx
      have hx' : x ∈ B.ker := by simpa [radical] using hx
      exact DFunLike.congr_fun h (⟨x,hx'⟩ : B.ker)
  have h := square_dichotomy C.q B hB (bias_pos C) (probe (flat C) a.val)
  have h0 := square_dichotomy C.q B hB (bias_pos C) (0 : C.H →+ Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true] at h0
  simp only [he,← h0] at h
  have Hχ : χ a.val (encode C.b).val ^ 2 = 1 := by
    rcases chi_cases a.val (encode C.b).val with hh|hh <;> rw [hh] <;> decide
  have h' : walsh (P C) a.val ^ 2 =
      if (probe (flat C) a.val).comp B.ker.subtype=0 then GeneralCarrierSpectrum.bias C^2 else 0 := by
    rw [P_walsh,mul_pow,Hχ,one_mul,h]
    rfl
  simp only [support,Finset.mem_filter,Finset.mem_univ,true_and]
  split at h' <;> rename_i hh
  · have hp := pow_pos (bias_pos C) 2
    exact iff_of_true (by intro hz; rw [hz,zero_pow (by decide)] at h'; omega) hh
  · exact iff_of_false (fun he => he (eq_zero_of_pow_eq_zero h')) hh

private theorem medium (C : Chart F (8*128) 32 2) (hq : QuadraticPolar.hasPolar C.q)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a)
    (hS : GeneralCarrierSpectrum.bias C=16 ∨ GeneralCarrierSpectrum.bias C=32) : False := by
  classical
  let s := (128:Int)*GeneralCarrierSpectrum.bias C
  obtain ⟨B,hB⟩ := hq
  have h0sq := square_dichotomy C.q B hB (bias_pos C) (0 : C.H→+Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true,C.card] at h0sq
  change GeneralCarrierSpectrum.bias C^2=128*((radical B).card:Int) at h0sq
  have hC : 1<(radical B).card := by
    rcases hS with h|h <;> rw [h] at h0sq <;> norm_num at h0sq <;> omega
  have hl : ({(0:C.H)}:Finset C.H).card<(radical B).card := by simpa using hC
  obtain ⟨t,ht,ht0⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  have ht' : t∈B.ker := by simpa [radical] using ht
  have ht0' : t≠0 := by simpa using ht0
  let u := encode (C.incl t)
  have hu : u.val≠FlatRemoval.origin := by
    intro he
    rw [←encode_zero] at he
    have H : C.incl t=0 := encode_inj (Subtype.ext he)
    rw [←map_zero C.incl] at H
    exact ht0' (C.injective H)
  have hχ (a : Label) (ha : a∈support C) : χ u.val a.val=1 := by
    have hh := (support_iff C B hB a).mp ha
    have he := DFunLike.congr_fun hh (⟨t,ht'⟩:B.ker)
    change probe (flat C) a.val t=0 at he
    have hp (b : Bool) : phase (toBit b)=sgn b := by cases b <;> decide
    have hz : phase (probe (flat C) a.val t)=χ a.val u.val := hp _
    rw [he,show phase 0=1 by decide,chi_symm] at hz
    exact hz.symm
  have hs : 0<s ∧ s≤4096 := by dsimp [s]; omega
  obtain ⟨v,hv,hEven,hTwo⟩ := BentCoset.even_test (G C) (L C) (J C) s u hu
    ⟨hs.1.le,hs.2⟩ (L0 C h0) (positive C (by decide) (by decide) hpos) (fun a _ => decomp C a) (parity C hpar)
    (fun a ha => J_off C ⟨B,hB⟩ a (fun h => by have he := hχ a h; omega))
  have hvH : v∉support C := fun h => by have he := hχ v h; omega
  have hv0 : v.val≠FlatRemoval.origin := by
    intro he
    rw [he,FlatRemoval.chi_origin] at hv
    omega
  have hE := support_energy C ⟨B,hB⟩
  have hOrigin : (⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩:Label)∈support C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    change walsh (P C) FlatRemoval.origin≠0
    rw [walsh_origin]
    exact ne_of_gt (bias_pos C)
  rcases hS with hS|hS
  · have hCS : (support C).card=8192 := by generalize (support C).card = m at hE ⊢; rw [hS] at hE; norm_num at hE; omega
    have hT : (Finset.univ.filter (fun x : Label => χ u.val x.val=1)).card=8192 := by
      let T := Finset.univ.filter (fun x : Label => χ u.val x.val=1)
      let N := Finset.univ.filter (fun x : Label => χ u.val x.val≠1)
      have hflip (x : Label) : χ u.val (xorEquiv v x).val = -χ u.val x.val := by
        change χ u.val (xorWord x.val v.val)=_
        rw [chi_symm,chi_xorWord _ _ _ ((mem_words_length x.property).trans
          (mem_words_length v.property).symm),chi_symm x.val u.val,chi_symm v.val u.val,hv,mul_neg,mul_one]
      have hMap : T.map (xorEquiv v).toEmbedding = N := by
        ext x
        constructor
        · intro hx
          obtain ⟨y,hy,h⟩ := Finset.mem_map.mp hx
          change xorEquiv v y=x at h
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
          rw [←h,hflip,(Finset.mem_filter.mp hy).2]
          decide
        · intro hx
          refine Finset.mem_map.mpr ⟨xorEquiv v x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,
            (xorEquiv v).symm_apply_apply x⟩
          have h : χ u.val x.val≠1 := (Finset.mem_filter.mp hx).2
          rcases chi_cases u.val x.val with h'|h'
          · exact (h h').elim
          · rw [hflip,h',neg_neg]
      have hN : N.card=T.card := by rw [←hMap,Finset.card_map]
      have hC := Finset.card_filter_add_card_filter_not
        (s:=(Finset.univ:Finset Label)) (p:=fun x=>χ u.val x.val=1)
      change T.card+N.card=Finset.univ.card at hC
      rw [Finset.card_univ,nat_card_label] at hC
      change T.card=8192
      omega
    have hS_eq : support C = Finset.univ.filter (fun x : Label => χ u.val x.val=1) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hχ x hx⟩
      · rw [hCS,hT]
    have hOn (x : Label) (hx : χ u.val x.val=1) :
        J C x.val=2048 ∨ J C x.val= -2048 := by
      have he := walsh_square C ⟨B,hB⟩ x
      have hh : x∈support C := hS_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
      rw [ite_eq_left hh,hS] at he
      have hF : (walsh (P C) x.val-16)*(walsh (P C) x.val+16)=0 := by linear_combination he
      unfold J
      rcases mul_eq_zero.mp hF with h|h <;> omega
    obtain ⟨x,hx⟩ := HyperplaneCorrection.large_raw (G C) (L C) (J C) u
      (by rw [L0 C h0,hS]; decide) (positive C (by decide) (by decide) hpos)
      (fun a _ => decomp C a) (parity C hpar)
      (fun a ha => J_off C ⟨B,hB⟩ a (fun h => by have he := hχ a h; omega))
      hOn v hv hEven hTwo
    rw [hT,rawJ] at hx
    by_cases h : x∈points (flat C)
    · obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
      change point (flat C) p=x at hp
      have hx' := hx
      rw [←hp,P_at] at hx'
      unfold phase at hx'
      split at hx' <;> norm_num at hx'
    · rw [P_off C x h] at hx
      norm_num at hx
  · have hcard : (support C).card≤2048 := by generalize (support C).card = m at hE ⊢; rw [hS] at hE; norm_num at hE; omega
    exact ExtendedBoundaryCorrection.impossible (G C) (L C) (J C) s (support C)
      hs (hcard.trans (by decide)) hOrigin (fun _=>hcard) (L0 C h0)
      (positive C (by decide) (by decide) hpos) (fun a _=>decomp C a) (parity C hpar)
      (J_off C ⟨B,hB⟩) v hv0 hvH hEven hTwo

/-- On the 128-point carrier, the two smaller biases are impossible. -/
theorem only_maximum (C : Chart F (8*128) 32 2) (hq : QuadraticPolar.hasPolar C.q)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a) : GeneralCarrierSpectrum.bias C=64 := by
  let b := GeneralCarrierSpectrum.bias C
  have hb : 0<b := bias_pos C
  have hcard : Fintype.card C.H=2^7 := C.card
  obtain ⟨n,hn⟩ := bias_power 7 hcard C.q hq hb
  change b=(2:Int)^n at hn
  have hb' := bias_eq C.q
  change b=_ at hb'
  rw [hcard] at hb'
  have hl := C.hweight.1
  have hBound : b≤64 := by omega
  have hn' : n≤6 := by
    by_cases h : n≤6
    · exact h
    exfalso
    have H : (2:Int)^7≤(2:Int)^n := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hn] at H
    norm_num at H
    omega
  have hMin : 4≤n := by
    by_cases h : 4≤n
    · exact h
    exfalso
    have H : (2:Int)^n≤(2:Int)^3 := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hn] at H
    norm_num at H
    have hE := support_energy C hq
    have hC := Finset.card_le_univ (support C)
    rw [nat_card_label] at hC
    change ((support C).card:Int)*b^2=2097152 at hE
    have hB : b^2≤64 := by nlinarith [mul_nonneg (show 0≤8-b by omega) (show 0≤8+b by omega)]
    have hP := mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg (support C).card)
    omega
  have H : n=4 ∨ n=5 ∨ n=6 := by omega
  rcases H with h|h|h <;> rw [h] at hn <;> norm_num at hn
  · exact (medium C hq h0 hpar hpos (Or.inl hn)).elim
  · exact (medium C hq h0 hpar hpos (Or.inr hn)).elim
  · exact hn

#print axioms only_maximum
end
end Zaremsky.CarrierSixteen
