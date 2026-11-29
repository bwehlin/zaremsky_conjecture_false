import ZaremskyMaskCorrection

namespace Zaremsky.MiddleBias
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

private theorem diff_parity (F : Word → Int) (hpar : ∀ a ∈ labels, F a % 2 = w a % 2)
    (t x : Label) (he : w t.val % 2 = 0) (b : Bool) :
    (G F x.val - sgn b * G F (xorEquiv t x).val) % 2 = polarValue x.val t.val := by
  have h := parity_polar_formula x.val t.val ((mem_words_length x.property).trans (mem_words_length t.property).symm)
  rw [he] at h
  have h0 := parity_G F hpar x.val x.property
  have h1 := parity_G F hpar (xorEquiv t x).val (xorEquiv t x).property
  change G F (xorWord x.val t.val) % 2 = w (xorWord x.val t.val) % 2 at h1
  change (G F x.val-sgn b*G F (xorWord x.val t.val))%2 = _
  let z := (((dot x.val t.val).toNat : Int)+
      ((bits x.val % 2 : Nat):Int)*((bits t.val % 2 : Nat):Int))
  change (G F x.val-sgn b*G F (xorWord x.val t.val))%2 = z % 2
  have hh : w (xorWord x.val t.val) % 2 = (w x.val % 2 + z) % 2 := by
    rw [h]
    congr 1
    unfold z
    omega
  cases b <;> simp only [sgn,if_true,if_false,Bool.false_eq_true,one_mul,neg_one_mul] <;> omega

theorem middle_bias_impossible (F : Word → Int) (Q : Quad 14)
    (h0 : F FlatRemoval.origin = 6)
    (hpar : ∀ x ∈ labels, F x % 2 = w x % 2)
    (hpos : ∀ x ∈ labels, 0 ≤ walsh F x)
    (hscale : ∀ x ∈ labels, walsh F x % 8 = 0)
    (hQ : ∀ x ∈ labels, (walsh F x / 8) % 2 = Q.eval x % 2)
    (hb : rawBias Q = 1024 ∨ rawBias Q = 2048 ∨ rawBias Q = 4096) : False := by
  classical
  let s := rawBias Q
  have hs : 0 < s ∧ s ≤ 4096 := by change s = 1024 ∨ s = 2048 ∨ s = 4096 at hb; omega
  let H := support Q
  have hHcard : H.card ≤ 256 := by
    have hc := support_energy Q hs.1
    change (H.card:Int)*s^2 = _ at hc
    change s = 1024 ∨ s = 2048 ∨ s = 4096 at hb
    generalize H.card = m at hc ⊢
    rcases hb with h | h | h <;> rw [h] at hc <;> norm_num at hc <;> omega
  have hR := L_positive F Q hpos hscale hQ
  obtain ⟨t,htH,hte,hval⟩ := middle_even_test F Q h0 hpar hR hb
  obtain ⟨b,hb'⟩ : ∃ b : Bool, G F t.val = 2*sgn b := by
    rcases hval with h | h
    · exact ⟨false, h.trans (by decide)⟩
    · exact ⟨true, h.trans (by decide)⟩
  have hJ (x : Label) (h : x ∉ H) : J Q x.val = 0 := by
    have h0 : walsh (maskPhase Q) x.val = 0 := by
      by_cases he : walsh (maskPhase Q) x.val = 0
      · exact he
      · exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))
    simp [J,h0]
  have ht0 : t.val ≠ FlatRemoval.origin := by
    intro h
    apply htH
    unfold support
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h'
    rw [h] at h'
    exact (ne_of_gt hs.1) h'
  let P (x : Word) := L F Q x - sgn b * L F Q (xorWord x t.val)
  have hp (x : Word) (hx : x ∈ labels) : 0 ≤ walsh P x := by
    have h := hR x hx
    cases b
    · have h' : P = fun x => L F Q x - L F Q (xorWord x t.val) := by funext x; simp [P,sgn]
      rw [h',walsh_translate_sub _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> (simp [sgn,ht]; try omega)
    · have h' : P = fun x => L F Q x + L F Q (xorWord x t.val) := by
        funext x; simp [P,sgn,sub_eq_add_neg]
      rw [h',walsh_translate_add _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> (simp [sgn,ht]; try omega)
  have hP0 : P FlatRemoval.origin = s := by
    have hz : xorWord FlatRemoval.origin t.val = t.val :=
      xor_zero_left _ 14 (mem_words_length t.property)
    unfold P
    rw [hz,L_origin F Q h0]
    have hL : L F Q t.val = 4096 * (2*sgn b) := by rw [L,hJ t htH,hb',sub_zero]
    rw [hL]
    cases b <;> simp [sgn] <;> omega
  have hbound (x : Label) : -s ≤ P x.val ∧ P x.val ≤ s := by
    have h := pd_bound_at_diagonal P hp _ x.property
    change -P FlatRemoval.origin ≤ P x.val ∧ P x.val ≤ P FlatRemoval.origin at h
    rwa [hP0] at h
  let K := H ∪ H.image (xorEquiv t)
  have hK : K.card ≤ 512 := Finset.card_union_le _ _ |>.trans (by
    have h := Finset.card_image_le (s := H) (f := xorEquiv t)
    omega)
  have hOut (x : Label) (hx : x ∉ K) :
      P x.val = 4096*(G F x.val-sgn b*G F (xorEquiv t x).val) := by
    have h1 : x ∉ H := fun h => hx (Finset.mem_union_left _ h)
    have h2 : xorEquiv t x ∉ H := by
      intro hh
      apply hx
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨xorEquiv t x,hh,(xorEquiv t).symm_apply_apply x⟩
    have h3 := hJ x h1
    have h4 := hJ (xorEquiv t x) h2
    change J Q (xorWord x.val t.val) = 0 at h4
    change P x.val = 4096*(G F x.val-sgn b*G F (xorWord x.val t.val))
    unfold P L
    rw [h3,h4]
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
    have h := diff_parity F hpar t y hte b
    rw [hy] at h
    omega
  have hxSat := sat x hx hxK
  have hs4096 : s = 4096 := by have h := hbound x; omega
  let T := K ∪ K.image (xorEquiv x)
  have hT : T.card ≤ 1024 := Finset.card_union_le _ _ |>.trans (by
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
    have h := diff_parity F hpar t (xorEquiv y x) hte b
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

#print axioms middle_bias_impossible
end Zaremsky.MiddleBias
