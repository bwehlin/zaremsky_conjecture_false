import ZaremskyDisjointCorrection

namespace Zaremsky.GeneralQuadraticCase
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.QuadraticWeight Zaremsky.QuadraticWalsh Zaremsky.MaskChart
open Zaremsky.GeneralCarrierSpectrum Zaremsky.GeneralCarrierRemainder
open Zaremsky.TwoFlatObstruction

variable {F : Word→Int} {j : Int} {m : Nat}

noncomputable section
theorem support_iff (C : Chart F (8*j) m 2) (B : RankTwoPolar.Form C.H)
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

private theorem large_impossible (C : Chart F (8*j) m 2)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels, F a%2=w a%2)
    (hcap : ∀ a∈labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a∈labels, 0≤walsh F a)
    (hq : QuadraticPolar.hasPolar C.q)
    (hj : 0<j) (hjm : j*(m:Int)=4096) (hmC : 102<m)
    (hs : GeneralCarrierSpectrum.bias C=2*(m:Int)) : False := by
  classical
  obtain ⟨B,hB⟩ := hq
  have hm : 4 * weight C.q = Fintype.card C.H := by
    have h := bias_eq C.q
    change GeneralCarrierSpectrum.bias C = _ at h
    rw [hs,C.card] at h
    norm_num at h
    rw [C.card]
    norm_num
    omega
  obtain ⟨a,_,ha,hidx⟩ := min_coset C.q B hB hm
  have hc : Nat.card B.ker=m := by
    have h := B.ker.card_mul_index
    rw [hidx,Nat.card_eq_fintype_card (α:=C.H),C.card] at h
    change Nat.card B.ker*4=4*m at h
    omega
  let : Fintype B.ker := Fintype.ofFinite _
  let A : IndexedFlat B.ker :=
    ⟨encode (C.b+C.incl a),fun x => encode (C.incl x.val),
      by simp only [AddSubgroup.coe_zero,map_zero]; exact encode_zero,
      fun x y => by simp only [AddSubgroup.coe_add,map_add]; exact encode_add _ _,
      fun _ _ h => Subtype.ext (C.injective (encode_inj h))⟩
  have hk : (8*j)*(Fintype.card B.ker : Int) = 32768 := by
    rw [← Nat.card_eq_fintype_card,hc]
    linear_combination 8*hjm
  have hA (x : B.ker) : point A x = encode (C.b+C.incl (a+x.val)) := by
    apply Subtype.ext
    have h := (encode_add (C.b+C.incl a) (C.incl x.val)).symm
    change xorWord (encode (C.b+C.incl a)).val (encode (C.incl x.val)).val =
      (encode (C.b+C.incl (a+x.val))).val
    rwa [map_add,← add_assoc]
  have hdom (i : Word) (hi : i ∈ labels) : walsh (physical A) i ≤ walsh F i := by
    let I : Label := ⟨i,hi⟩
    change walsh (physical A) I.val ≤ walsh F I.val
    rw [raw_indicator A (8*j) hk]
    by_cases he : I ∈ points A
    · obtain ⟨t,_,ht⟩ := Finset.mem_map.mp he
      change point A t=I at ht
      have hq : C.q (a+t.val) = 1 := (ha _).mpr (by
        rw [add_comm,add_sub_cancel_right]
        exact t.property)
      have h := (C.eval (a+t.val)).trans hq
      rw [ite_eq_left he]
      have hc := MaskChart.cost F (8*j) (by omega) hpos _ h
      rw [←hA,ht] at hc
      exact hc
    · rw [ite_eq_right he]
      exact hpos i hi
  have h := RecoveryCandidate.dominated_flat_small A F h0 hpar hcap hdom
  rw [← Nat.card_eq_fintype_card] at h
  change Nat.card B.ker≤102 at h
  rw [hc] at h
  omega

private theorem medium (C : Chart F (8*j) m 2) (hq : QuadraticPolar.hasPolar C.q)
    (hcases : (j=16 ∧ m=256) ∨ (j=32 ∧ m=128))
    (hj : 0<j) (hjm : j*(m:Int)=4096)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hpos : ∀ a∈labels,0≤walsh F a)
    (hS : j*GeneralCarrierSpectrum.bias C=1024 ∨ j*GeneralCarrierSpectrum.bias C=2048 ∨
      j*GeneralCarrierSpectrum.bias C=4096) : False := by
  classical
  let b := GeneralCarrierSpectrum.bias C
  let s := j*b
  change j*b=1024 ∨ j*b=2048 ∨ j*b=4096 at hS
  obtain ⟨B,hB⟩ := hq
  have h0sq := square_dichotomy C.q B hB (bias_pos C) (0 : C.H→+Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true,C.card] at h0sq
  let z := (radical B).card
  change b^2=(↑(2^2*m : Nat):Int)*(z:Int) at h0sq
  have hC : 1<z := by
    rcases hcases with ⟨hJ,hM⟩|⟨hJ,hM⟩ <;> rcases hS with hs|hs|hs <;> rw [hJ] at hs <;> rw [hM] at h0sq
    · have h : b=64 := by omega
      rw [h] at h0sq
      norm_num at h0sq
      omega
    · have h : b=128 := by omega
      rw [h] at h0sq
      norm_num at h0sq
      omega
    · have h : b=256 := by omega
      rw [h] at h0sq
      norm_num at h0sq
      omega
    · have h : b=32 := by omega
      rw [h] at h0sq
      norm_num at h0sq
      omega
    · have h : b=64 := by omega
      rw [h] at h0sq
      norm_num at h0sq
      omega
    · have h : b=128 := by omega
      rw [h] at h0sq
      norm_num at h0sq
      omega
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
    ⟨hs.1.le,hs.2⟩ (L0 C h0) (positive C hj hjm hpos) (fun a _ => decomp C a) (parity C hpar)
    (fun a ha => J_off C ⟨B,hB⟩ a (fun h => by have he := hχ a h; omega))
  have hvH : v∉support C := fun h => by have he := hχ v h; omega
  have hv0 : v.val≠FlatRemoval.origin := by
    intro he
    rw [he,FlatRemoval.chi_origin] at hv
    omega
  by_cases he : s=1024
  · apply DisjointCorrection.impossible (G C) (L C) (J C) s (by omega)
      (L0 C h0) (positive C hj hjm hpos) (fun a _ => decomp C a) (parity C hpar)
      (J_bound C hj ⟨B,hB⟩) v hv0 (J_off C ⟨B,hB⟩ _ hvH) _ hTwo
    intro a
    by_cases ha : a∈support C
    · right
      apply J_off C ⟨B,hB⟩
      intro H
      have hh := hχ _ H
      change χ u.val (xorWord a.val v.val)=1 at hh
      rw [chi_symm,chi_xorWord _ _ _ ((mem_words_length a.property).trans (mem_words_length v.property).symm),
        chi_symm a.val u.val,chi_symm v.val u.val,hχ _ ha,hv] at hh
      omega
    · exact Or.inl (J_off C ⟨B,hB⟩ _ ha)
  · have hE := support_energy C ⟨B,hB⟩
    let c := (support C).card
    change (c:Int)*b^2=65536*(m:Int) at hE
    have hcard : c<4096 := by
      clear_value c
      have h : j*b≠1024 := he
      have HS : j*b=2048 ∨ j*b=4096 := by omega
      rcases hcases with ⟨hJ,hM⟩|⟨hJ,hM⟩ <;> rcases HS with hs|hs <;> rw [hJ] at hs <;> rw [hM] at hE
      · have h : b=128 := by omega
        rw [h] at hE
        norm_num at hE
        omega
      · have h : b=256 := by omega
        rw [h] at hE
        norm_num at hE
        omega
      · have h : b=64 := by omega
        rw [h] at hE
        norm_num at hE
        omega
      · have h : b=128 := by omega
        rw [h] at hE
        norm_num at hE
        omega
    have hcard' : s=4096 → c<2048 := by
      intro ht
      clear_value c
      change j*b=4096 at ht
      rcases hcases with ⟨hJ,hM⟩|⟨hJ,hM⟩ <;> rw [hJ] at ht <;> rw [hM] at hE
      · have h : b=256 := by omega
        rw [h] at hE
        norm_num at hE
        omega
      · have h : b=128 := by omega
        rw [h] at hE
        norm_num at hE
        omega
    exact CarrierCorrection.off_support_two_impossible_wide (G C) (L C) (J C) s (support C)
      hs hcard hcard' (L0 C h0) (positive C hj hjm hpos) (fun a _ => decomp C a)
      (parity C hpar) (J_off C ⟨B,hB⟩) v hv0 hvH hEven hTwo

private theorem scalar (s : Int) (hPower : ∃ n : Nat,s=(2:Int)^n) (hS : s≤8192) :
    s≤512 ∨ s=1024 ∨ s=2048 ∨ s=4096 ∨ s=8192 := by
  obtain ⟨n,hn⟩ := hPower
  have hBound : n≤13 := by
    by_cases h : n≤13
    · exact h
    exfalso
    have H : (2:Int)^14≤(2:Int)^n := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hn] at H
    norm_num at H
    omega
  by_cases h : n≤9
  · have H : (2:Int)^n≤(2:Int)^9 := pow_le_pow_right₀ (by decide) h
    rw [←hn] at H
    norm_num at H
    exact Or.inl H
  have H : n=10 ∨ n=11 ∨ n=12 ∨ n=13 := by omega
  rcases H with z|z|z|z <;> norm_num [hn,z]

/-- Quadratic carriers at denominators 128 and 64 are impossible.
The two scales share the symbolic correction and coset argument. -/
theorem impossible (C : Chart F (8*j) m 2) (hq : QuadraticPolar.hasPolar C.q)
    (hcases : (j=16 ∧ m=256) ∨ (j=32 ∧ m=128))
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : False := by
  have hj : 0<j := by rcases hcases with h|h <;> omega
  have hm : 102<m := by rcases hcases with h|h <;> omega
  have hjm : j*(m:Int)=4096 := by
    rcases hcases with ⟨hJ,hM⟩|⟨hJ,hM⟩ <;> rw [hJ,hM] <;> decide
  let b := GeneralCarrierSpectrum.bias C
  let s := j*b
  have hp : 0<b := bias_pos C
  have hw : m≤weight C.q := C.hweight.1
  have h0C := bias_eq C.q
  change b=_ at h0C
  have hcap' : b≤2*(m:Int) := by
    rw [C.card] at h0C
    push_cast at h0C
    change b=(4:Int)*m-2*(weight C.q:Int) at h0C
    omega
  have hbound : s≤8192 := by
    have he := mul_le_mul_of_nonneg_left hcap' hj.le
    have hh : j*(2*(m:Int))=8192 := by linear_combination 2*hjm
    change j*b≤8192
    rw [hh] at he
    exact he
  have hPow : ∃ n : Nat,s=(2:Int)^n := by
    have hk : ∃ n : Nat,b=(2:Int)^n := by
      have hc := C.card
      change Fintype.card C.H=4*m at hc
      rcases hcases with ⟨hJ,hM⟩|⟨hJ,hM⟩
      · have H : 4*m=2^10 := by rw [hM]; decide
        exact bias_power 10 (hc.trans H) C.q hq hp
      · have H : 4*m=2^9 := by rw [hM]; decide
        exact bias_power 9 (hc.trans H) C.q hq hp
    obtain ⟨n,hn⟩ := hk
    change ∃ a : Nat,j*b=(2:Int)^a
    rcases hcases with ⟨hJ,_⟩|⟨hJ,_⟩
    · refine ⟨4+n,?_⟩
      rw [pow_add,←hn,hJ]
      rfl
    · refine ⟨5+n,?_⟩
      rw [pow_add,←hn,hJ]
      rfl
  rcases scalar s hPow hbound with h|h|h|h|h
  · have hs : 0≤s := mul_nonneg hj.le hp.le
    have hN := norm C hj hjm h0 (positive C hj hjm hpos)
    change WalshNorm.rawNorm (G C)≤98304+4*s at hN
    exact BentCorrection.small_correction_impossible (G C) (L C) (J C)
      4096 s (by decide) hs (by omega) (G0 C h0) (L0 C h0) (positive C hj hjm hpos)
      (fun a ha => J_bound C hj hq ⟨a,ha⟩) (fun a _ => decomp C a) (parity C hpar) (by
        change WalshNorm.rawNorm (G C)≤100352
        omega)
  · exact medium C hq hcases hj hjm h0 hpar hpos (Or.inl h)
  · exact medium C hq hcases hj hjm h0 hpar hpos (Or.inr (Or.inl h))
  · exact medium C hq hcases hj hjm h0 hpar hpos (Or.inr (Or.inr h))
  · have hEq : j*(b-2*(m:Int))=0 := by change j*b=8192 at h; linear_combination h-2*hjm
    exact large_impossible C h0 hpar hcap hpos hq hj hjm hm
      (sub_eq_zero.mp ((mul_eq_zero.mp hEq).resolve_left (ne_of_gt hj)))

#print axioms impossible
end
end Zaremsky.GeneralQuadraticCase
