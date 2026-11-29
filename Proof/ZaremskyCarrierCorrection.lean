import ZaremskyMaskCorrection
import ZaremskyWalshNorm

namespace Zaremsky.CarrierCorrection
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples
open Zaremsky.QuadraticMaskSpectrum Zaremsky.MaskCorrection Zaremsky.TailProjection

private theorem bits_pos (x : Label) (h : x.val ≠ FlatRemoval.origin) : 0 < bits x.val := by
  have hZ (t : Word) (hz : bits t = 0) : t = List.replicate t.length false := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      cases a
      · have h : bits t = 0 := by simpa [bits] using hz
        simp [List.replicate_succ,← ih h]
      · simp [bits] at hz
  by_cases hn : bits x.val = 0
  · exact False.elim (h ((hZ _ hn).trans (by rw [mem_words_length x.property]; rfl)))
  · omega

private noncomputable def half (t : Label) : Finset Label :=
  Finset.univ.filter (fun x => polarValue x.val t.val = 1)

private theorem half_card (t : Label) (ht : 0 < bits t.val) : (half t).card = 8192 := by
  have hu := polarFrequency_mem t.val t.property
  have hn := polarFrequency_nonzero t.val t.property ht
  have h := nontrivial_character_sum _ hu hn
  change (labels.map (χ (polarFrequency t.val))).sum = 0 at h
  rw [← sum_labels (χ (polarFrequency t.val))] at h
  have he (x : Label) : χ (polarFrequency t.val) x.val =
      1-2*(if polarValue x.val t.val = 1 then 1 else 0) := by
    rw [polarFrequency_sign _ _ ((mem_words_length x.property).trans (mem_words_length t.property).symm)]
    unfold polarValue
    split <;> omega
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,nat_card_label] at h
  change (16384:Int)-2*((half t).card:Int)=0 at h
  omega

private theorem polar_sum_zero (t x y : Label)
    (hx : polarValue x.val t.val = 1) (hy : polarValue y.val t.val = 1) :
    polarValue (xorEquiv y x).val t.val = 0 := by
  have H (a : Label) : χ (polarFrequency t.val) a.val = 1-2*polarValue a.val t.val :=
    polarFrequency_sign _ _ ((mem_words_length a.property).trans (mem_words_length t.property).symm)
  have he : χ (polarFrequency t.val) (xorEquiv y x).val =
      χ (polarFrequency t.val) x.val * χ (polarFrequency t.val) y.val := by
    change χ (polarFrequency t.val) (xorWord x.val y.val) = _
    rw [chi_symm _ (xorWord x.val y.val),
      chi_xorWord _ _ _ ((mem_words_length x.property).trans (mem_words_length y.property).symm),
      chi_symm x.val _, chi_symm y.val _]
  rw [H _,H x,H y,hx,hy] at he
  omega

private theorem diff_parity (G : Word → Int) (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (t x : Label) (he : w t.val % 2 = 0) (b : Bool) :
    (G x.val - sgn b * G (xorEquiv t x).val) % 2 = polarValue x.val t.val := by
  have h := parity_polar_formula x.val t.val ((mem_words_length x.property).trans (mem_words_length t.property).symm)
  rw [he] at h
  have h0 := hpar x.val x.property
  have h1 := hpar (xorEquiv t x).val (xorEquiv t x).property
  change G (xorWord x.val t.val) % 2 = w (xorWord x.val t.val) % 2 at h1
  change (G x.val-sgn b*G (xorWord x.val t.val))%2 = _
  let z := (((dot x.val t.val).toNat : Int)+
      ((bits x.val % 2 : Nat):Int)*((bits t.val % 2 : Nat):Int))
  change (G x.val-sgn b*G (xorWord x.val t.val))%2 = z % 2
  have hh : w (xorWord x.val t.val) % 2 = (w x.val % 2 + z) % 2 := by
    rw [h]
    congr 1
    unfold z
    omega
  cases b <;> simp only [sgn,ite_true,ite_false,Bool.false_eq_true,one_mul,neg_one_mul] <;> omega

/-- A supported correction at scale up to one cannot have an even,
off-support magnitude-two site when the support has fewer than 2048 labels. -/
theorem off_support_two_impossible_wide (G L J : Word → Int) (s : Int) (H : Finset Label)
    (hs : 0 < s ∧ s ≤ 4096) (hHcard : H.card < 4096) (hHs : s=4096 → H.card<2048)
    (hL0 : L FlatRemoval.origin = 8192+s)
    (hR : ∀ a ∈ labels, 0 ≤ walsh L a)
    (hdecomp : ∀ a ∈ labels, 4096 * G a = L a+J a)
    (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (hJ : ∀ a : Label, a ∉ H → J a.val = 0)
    (t : Label) (ht0 : t.val ≠ FlatRemoval.origin) (htH : t ∉ H) (hte : w t.val % 2 = 0)
    (hval : G t.val = 2 ∨ G t.val = -2) : False := by
  classical
  obtain ⟨b,hb'⟩ : ∃ b : Bool, G t.val = 2*sgn b := by
    rcases hval with h | h
    · exact ⟨false, h.trans (by decide)⟩
    · exact ⟨true, h.trans (by decide)⟩
  let P (x : Word) := L x - sgn b * L (xorWord x t.val)
  have hp (x : Word) (hx : x ∈ labels) : 0 ≤ walsh P x := by
    have h := hR x hx
    cases b
    · have h' : P = fun x => L x - L (xorWord x t.val) := by funext x; simp [P,sgn]
      rw [h',walsh_translate_sub _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> simp [sgn]
      omega
    · have h' : P = fun x => L x + L (xorWord x t.val) := by
        funext x; simp [P,sgn,sub_eq_add_neg]
      rw [h',walsh_translate_add _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> simp [sgn]
      omega
  have hP0 : P FlatRemoval.origin = s := by
    have hz : xorWord FlatRemoval.origin t.val = t.val :=
      xor_zero_left _ 14 (mem_words_length t.property)
    unfold P
    rw [hz,hL0]
    have hL : L t.val = 4096 * (2*sgn b) := by have h := hdecomp t t.property; rw [hJ t htH,hb',add_zero] at h; exact h.symm
    rw [hL]
    cases b <;> simp [sgn]
  have hbound (x : Label) : -s ≤ P x.val ∧ P x.val ≤ s := by
    have h := pd_bound_at_diagonal P hp _ x.property
    change -P FlatRemoval.origin ≤ P x.val ∧ P x.val ≤ P FlatRemoval.origin at h
    rwa [hP0] at h
  let K := H ∪ H.image (xorEquiv t)
  have hK : K.card < 8192 := lt_of_le_of_lt (Finset.card_union_le H (H.image (xorEquiv t))) (by
    have h := Finset.card_image_le (s := H) (f := xorEquiv t)
    omega)
  have hOut (x : Label) (hx : x ∉ K) :
      P x.val = 4096*(G x.val-sgn b*G (xorEquiv t x).val) := by
    have h1 : x ∉ H := fun h => hx (Finset.mem_union_left _ h)
    have h2 : xorEquiv t x ∉ H := by
      intro hh
      apply hx
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨xorEquiv t x,hh,(xorEquiv t).symm_apply_apply x⟩
    have h3 := hJ x h1
    have h4 := hJ (xorEquiv t x) h2
    change J (xorWord x.val t.val) = 0 at h4
    change P x.val = 4096*(G x.val-sgn b*G (xorWord x.val t.val))
    have g1 := hdecomp x.val x.property
    have g2 := hdecomp _ (xorEquiv t x).property
    change 4096*G (xorWord x.val t.val) = L (xorWord x.val t.val)+J (xorWord x.val t.val) at g2
    rw [h3,add_zero] at g1
    rw [h4,add_zero] at g2
    change L x.val - sgn b*L (xorWord x.val t.val) = _
    rw [← g1,← g2]
    ring
  have hHalf := half_card t (bits_pos t ht0)
  have hchoose (T : Finset Label) (hT : T.card < 8192) :
      ∃ x : Label, polarValue x.val t.val = 1 ∧ x ∉ T := by
    obtain ⟨x,hx,hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card (show T.card < (half t).card by omega)
    exact ⟨x,(Finset.mem_filter.mp hx).2,hx'⟩
  obtain ⟨x,hx,hxK⟩ := hchoose K (by omega)
  have sat (y : Label) (hy : polarValue y.val t.val = 1) (hy' : y ∉ K) :
      P y.val = 4096 ∨ P y.val = -4096 := by
    have hb := hbound y
    rw [hOut y hy'] at hb ⊢
    have h := diff_parity G hpar t y hte b
    rw [hy] at h
    omega
  have hxSat := sat x hx hxK
  have hs4096 : s = 4096 := by have h := hbound x; omega
  have hK' : K.card < 4096 := lt_of_le_of_lt (Finset.card_union_le H (H.image (xorEquiv t))) (by
    have h := Finset.card_image_le (s := H) (f := xorEquiv t)
    have h' := hHs hs4096
    omega)
  let T := K ∪ K.image (xorEquiv x)
  have hT : T.card < 8192 := lt_of_le_of_lt (Finset.card_union_le K (K.image (xorEquiv x))) (by
    have h := Finset.card_image_le (s := K) (f := xorEquiv x)
    omega)
  obtain ⟨y,hy,hyT⟩ := hchoose T (by omega)
  have hyK : y ∉ K := fun h => hyT (Finset.mem_union_left _ h)
  have hxyK : xorEquiv y x ∉ K := by
    intro h
    apply hyT
    apply Finset.mem_union_right
    have he : xorEquiv y x = xorEquiv x y := by
      apply Subtype.ext
      change xorWord x.val y.val = xorWord y.val x.val
      have hh (a b : Word) : xorWord a b = xorWord b a := by
        induction a generalizing b with
        | nil => cases b <;> rfl
        | cons a as ih => cases b with
          | nil => rfl
          | cons b bs => cases a <;> cases b <;> simp [xorWord,ih]
      exact hh _ _
    rw [he] at h
    apply Finset.mem_image.mpr
    exact ⟨xorEquiv x y,h,(xorEquiv x).symm_apply_apply y⟩
  have hzero : P (xorEquiv y x).val = 0 := by
    have h := diff_parity G hpar t (xorEquiv y x) hte b
    rw [polar_sum_zero t x y hx hy] at h
    have hB := hbound (xorEquiv y x)
    rw [hOut _ hxyK] at hB ⊢
    omega
  obtain ⟨c,hc⟩ : ∃ c : Bool, P y.val = sgn c * P FlatRemoval.origin := by
    rw [hP0,hs4096]
    rcases sat y hy hyK with h | h
    · exact ⟨false, h.trans (by decide)⟩
    · exact ⟨true, h.trans (by decide)⟩
  have h := pd_saturated_translate P hp y.val y.property c hc x.val x.property
  change P (xorEquiv y x).val = sgn c * P x.val at h
  rw [hzero] at h
  cases c <;> simp [sgn] at h <;> omega

theorem off_support_two_impossible (G L J : Word → Int) (s : Int) (H : Finset Label)
    (hs : 0 < s ∧ s ≤ 4096) (hHcard : H.card < 2048)
    (hL0 : L FlatRemoval.origin = 8192+s)
    (hR : ∀ a ∈ labels, 0 ≤ walsh L a)
    (hdecomp : ∀ a ∈ labels, 4096 * G a = L a+J a)
    (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (hJ : ∀ a : Label, a ∉ H → J a.val = 0)
    (t : Label) (ht0 : t.val ≠ FlatRemoval.origin) (htH : t ∉ H) (hte : w t.val % 2 = 0)
    (hval : G t.val = 2 ∨ G t.val = -2) : False :=
  off_support_two_impossible_wide G L J s H hs (by omega) (fun _ => hHcard)
    hL0 hR hdecomp hpar hJ t ht0 htH hte hval

/-- Global bent energy forces an even magnitude-two test off a medium
correction's support. The scalar constants cover the 13-dimensional carrier. -/
theorem even_test (G L J : Word → Int) (s : Int) (H : Finset Label)
    (hb : s=1024 ∨ s=2048 ∨ s=4096)
    (hH : if s=4096 then H.card ≤ 32 else H.card ≤ 512)
    (hN : Zaremsky.WalshNorm.rawNorm G ≤ 98304+4*s)
    (hL0 : L FlatRemoval.origin = 8192+s)
    (hR : ∀ a ∈ labels, 0 ≤ walsh L a)
    (hdecomp : ∀ a ∈ labels, 4096 * G a = L a+J a)
    (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
    (hJ : ∀ a : Label, -s ≤ J a.val ∧ J a.val ≤ s)
    (hOff : ∀ a : Label, a ∉ H → J a.val = 0) :
    ∃ t : Label, t ∉ H ∧ w t.val % 2 = 0 ∧ (G t.val=2 ∨ G t.val= -2) := by
  classical
  let D := if s=4096 then (16:Int) else 4
  have hs : 0 < s ∧ s ≤ 4096 := by omega
  have hb_even (a : Label) (he : w a.val % 2 = 0) : G a.val ^ 2 ≤ D := by
    have hP := pd_bound_at_diagonal (L) hR _ a.property
    change -L FlatRemoval.origin ≤ L a.val ∧
      L a.val ≤ L FlatRemoval.origin at hP
    rw [hL0] at hP
    have hj := hJ a
    have hpar' := hpar a.val a.property
    have hx : 4096 * G a.val = L a.val + J a.val := hdecomp a.val a.property
    by_cases hb' : s = 4096
    · have hdom : -4 ≤ G a.val ∧ G a.val ≤ 4 := by omega
      have h' := mul_nonneg (show 0 ≤ 4-G a.val by omega) (show 0 ≤ 4+G a.val by omega)
      simp only [D,hb',ite_true]
      nlinarith only [h']
    · have hs' : s ≤ 2048 := by omega
      have hdom : -2 ≤ G a.val ∧ G a.val ≤ 2 := by omega
      have h' := mul_nonneg (show 0 ≤ 2-G a.val by omega) (show 0 ≤ 2+G a.val by omega)
      simp only [D,hb',ite_false]
      nlinarith only [h']
  by_cases ht : ∃ t : Label, t ∉ H ∧ w t.val % 2 = 0 ∧ (G t.val = 2 ∨ G t.val = -2)
  · exact ht
  exfalso
  have hoff (a : Label) (hx : a ∉ H) (he : w a.val % 2 = 0) : G a.val = 0 := by
    have hP := pd_bound_at_diagonal (L) hR _ a.property
    change -L FlatRemoval.origin ≤ L a.val ∧
      L a.val ≤ L FlatRemoval.origin at hP
    rw [hL0] at hP
    have hD := hdecomp a.val a.property
    rw [hOff a hx,add_zero] at hD
    have h := hpar a.val a.property
    have hn : ¬ (G a.val = 2 ∨ G a.val = -2) := fun h => ht ⟨a,hx,he,h⟩
    omega
  have hPoint (a : Label) : parityPhase a.val * G a.val ^ 2 ≤
      (if a ∈ H then D else 0) - qbit (bits a.val) := by
    have hqa := w_mod_eq_qbit a.val
    rw [parityPhase_as_qbit]
    have hq : qbit (bits a.val) = 0 ∨ qbit (bits a.val) = 1 := by unfold qbit; split <;> simp
    rcases hq with hq | hq
    · have h := hb_even a (hqa.trans hq)
      by_cases he : a ∈ H
      · simpa [he,hq] using h
      · simp [he,hq,hoff a he (hqa.trans hq)]
    · have h := hpar a.val a.property
      have hn : G a.val ≠ 0 := by omega
      have h2 : (1:Int) ≤ G a.val ^ 2 := by
        rcases lt_or_gt_of_ne hn with h | h
        · have h' := mul_nonneg (show 0 ≤ -G a.val-1 by omega) (show 0 ≤ -G a.val+1 by omega)
          nlinarith only [h']
        · have h' := mul_nonneg (show 0 ≤ G a.val-1 by omega) (show 0 ≤ G a.val+1 by omega)
          nlinarith only [h']
      have hD : 0 ≤ D := by dsimp [D]; split <;> decide
      rw [hq]
      by_cases he : a ∈ H
      · rw [ite_eq_left he]
        linarith only [h2,hD]
      · rw [ite_eq_right he]
        linarith only [h2]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun a _ => hPoint a)
  simp only [Finset.sum_sub_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  have hfilter : Finset.univ.filter (fun a => a ∈ H) = H := by ext; simp
  rw [hfilter,mul_comm ((H).card:Int) D] at hsum
  have hOdd : 8128 ≤ ∑ a : Label, qbit (bits a.val) := by
    rw [sum_labels (fun a => qbit (bits a))]
    exact odd_count_at_least_8128
  let N := Zaremsky.WalshNorm.rawNorm G
  have hN0 : 0 ≤ N := Zaremsky.WalshNorm.norm_nonneg G
  have he := BentCorrection.signed_bent_energy G
  change -(128*N^2) ≤ _ at he
  change N ≤ 98304+4*s at hN
  by_cases ht : s=4096
  · simp only [D,ht,ite_true] at hsum hH
    have he' : (∑ x : Label, parityPhase x.val * (G x.val)^2) ≤ -7616 := by omega
    have hcap : N ≤ 114688 := by omega
    have hp := mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ 114688+N by omega)
    nlinarith only [he,he',hp]
  · simp only [D,ht,ite_false] at hsum hH
    have he' : (∑ x : Label, parityPhase x.val * (G x.val)^2) ≤ -6080 := by omega
    have hcap : N ≤ 106496 := by omega
    have hp := mul_nonneg (sub_nonneg.mpr hcap) (show 0 ≤ 106496+N by omega)
    nlinarith only [he,he',hp]

#print axioms even_test
#print axioms off_support_two_impossible
end Zaremsky.CarrierCorrection
