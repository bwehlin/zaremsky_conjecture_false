import ZaremskyDisjointCorrection

namespace Zaremsky.ExtendedBoundaryCorrection
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples
open Zaremsky.QuadraticMaskSpectrum Zaremsky.MaskCorrection Zaremsky.TailProjection

theorem bits_pos (x : Label) (h : x.val ≠ FlatRemoval.origin) : 0 < bits x.val := by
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

theorem diff_parity (G : Word → Int) (hpar : ∀ a ∈ labels, G a % 2 = w a % 2)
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
  cases b <;> simp only [sgn,if_true,if_false,Bool.false_eq_true,one_mul,neg_one_mul] <;> omega

theorem impossible (G L J : Word → Int) (s : Int) (H : Finset Label)
    (hs : 0 < s ∧ s ≤ 4096) (hHcard : H.card ≤ 4096)
    (hOrigin : (⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩:Label)∈H) (hHs : s=4096 → H.card≤2048)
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
      cases ht : dot x t.val <;> (simp [sgn,ht]; try omega)
    · have h' : P = fun x => L x + L (xorWord x t.val) := by
        funext x; simp [P,sgn,sub_eq_add_neg]
      rw [h',walsh_translate_add _ _ _ t.property hx]
      unfold χ
      cases ht : dot x t.val <;> (simp [sgn,ht]; try omega)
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
  have hK : K.card ≤ 8192 := le_trans (Finset.card_union_le H (H.image (xorEquiv t))) (by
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
  let o : Label := ⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩
  have ho : o∈K := Finset.mem_union_left _ hOrigin
  have hKo : (K.erase o).card<8192 := by
    rw [Finset.card_erase_of_mem ho]
    omega
  obtain ⟨x,hx,hxK'⟩ := hchoose (K.erase o) hKo
  have hx0 : x≠o := by
    intro he
    have h := polarFrequency_sign x.val t.val
      ((mem_words_length x.property).trans (mem_words_length t.property).symm)
    rw [hx,he] at h
    change χ (polarFrequency t.val) FlatRemoval.origin=1-2*1 at h
    rw [FlatRemoval.chi_origin] at h
    omega
  have hxK : x∉K := fun h => hxK' (Finset.mem_erase.mpr ⟨hx0,h⟩)
  have sat (y : Label) (hy : polarValue y.val t.val = 1) (hy' : y ∉ K) :
      P y.val = 4096 ∨ P y.val = -4096 := by
    have hb := hbound y
    rw [hOut y hy'] at hb ⊢
    have h := diff_parity G hpar t y hte b
    rw [hy] at h
    omega
  have hxSat := sat x hx hxK
  have hs4096 : s = 4096 := by have h := hbound x; omega
  have hK' : K.card ≤ 4096 := le_trans (Finset.card_union_le H (H.image (xorEquiv t))) (by
    have h := Finset.card_image_le (s := H) (f := xorEquiv t)
    have h' := hHs hs4096
    omega)
  let T := K ∪ K.image (xorEquiv x)
  have hT : T.card ≤ 8192 := le_trans (Finset.card_union_le K (K.image (xorEquiv x))) (by
    have h := Finset.card_image_le (s := K) (f := xorEquiv x)
    omega)
  have hoT : o∈T := Finset.mem_union_left _ ho
  have hTo : (T.erase o).card<8192 := by
    rw [Finset.card_erase_of_mem hoT]
    omega
  obtain ⟨y,hy,hyT'⟩ := hchoose (T.erase o) hTo
  have hyT : y∉T := by
    intro h
    apply hyT'
    refine Finset.mem_erase.mpr ⟨?_,h⟩
    intro he
    have hs := polarFrequency_sign y.val t.val
      ((mem_words_length y.property).trans (mem_words_length t.property).symm)
    rw [hy,he] at hs
    change χ (polarFrequency t.val) FlatRemoval.origin=1-2*1 at hs
    rw [FlatRemoval.chi_origin] at hs
    omega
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

#print axioms impossible
end Zaremsky.ExtendedBoundaryCorrection
