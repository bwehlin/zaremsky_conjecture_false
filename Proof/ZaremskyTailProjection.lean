import ZaremskyAffineBaseline
import ZaremskyParityVariance
import Mathlib.Tactic.Linarith

namespace Zaremsky.TailProjection
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.ResidualSamples

variable {P : Type*} [AddCommGroup P] [Fintype P]

noncomputable def project (A : IndexedFlat P) (f : Word → Int) (x : Word) : Int :=
  ∑ p : P, f (xorWord x (A.shift p).val)

theorem nat_card_label : Fintype.card Label = 16384 := by
  have h := sum_labels (fun _ => (1 : Int))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  have hconst : (labels.map (fun _ => (1:Int))).sum = 16384 := by
    change S labels (fun _ => 1) = 16384
    rw [sum_ones, labels, words_count]
    decide
  rw [hconst] at h
  omega

omit [Fintype P] in
private theorem summed_translate (A : IndexedFlat P) (f : Word → Int) (p : P) :
    (∑ x : Label, f (xorWord x.val (A.shift p).val)) = ∑ x : Label, f x.val :=
  Fintype.sum_equiv (xorEquiv (A.shift p)) _ _ (fun _ => rfl)

theorem walsh_project (A : IndexedFlat P) (f : Word → Int) (a : Label)
    [DecidableEq (P →+ Bit)] :
    walsh (project A f) a.val =
      if probe A a.val = 0 then (Fintype.card P : Int) * walsh f a.val else 0 := by
  have hterm (p : P) : χ a.val (A.shift p).val = phase (probe A a.val p) := by
    change sgn (dot a.val (A.shift p).val) = phase (toBit (dot a.val (A.shift p).val))
    cases dot a.val (A.shift p).val <;> decide
  have h :
      walsh (project A f) a.val = ∑ p : P, walsh (fun x => f (xorWord x (A.shift p).val)) a.val := by
    change ((labels.map (fun x => project A f x * χ a.val x)).sum) = _
    rw [← sum_labels (fun x => project A f x * χ a.val x)]
    simp only [project,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [sum_labels (fun x => f (xorWord x (A.shift p).val) * χ a.val x)]
    rfl
  rw [h]
  simp only [walsh_translate _ _ _ (A.shift _).property a.property, hterm, ← Finset.sum_mul,
    phase_sum]
  by_cases h0 : probe A a.val = 0 <;> simp [h0]

private theorem sum_sq_parseval (f : Word → Int) :
    (∑ x : Label, walsh f x.val ^ 2) = 16384 * ∑ x : Label, f x.val ^ 2 := by
  simp only [pow_two]
  rw [sum_labels (fun x => walsh f x * walsh f x), sum_labels (fun x => f x * f x)]
  exact raw_parseval f

private theorem sum_even_odd {ι : Type*} [Fintype ι] (f : ι → Int) :
    4 * ((Fintype.card ι : Int) * ∑ i, f i ^ 2) - 4 * (∑ i, f i)^2 ≥
      (Fintype.card ι : Int)^2 - (∑ i, (1 - 2 * ParityVariance.odd (f i)))^2 := by
  classical
  let s : Finset ι := Finset.univ
  have conv (g : ι → Int) : ParityVariance.total s.toList g = ∑ i : ι, g i := by
    unfold ParityVariance.total
    rw [← List.sum_toFinset g s.nodup_toList, Finset.toList_toFinset]
  have h := ParityVariance.variance_at_least_parity s.toList f
  rw [conv,conv,conv,conv,Finset.length_toList,Finset.card_univ] at h
  let E := ∑ i : ι, ParityVariance.even (f i)
  let O := ∑ i : ι, ParityVariance.odd (f i)
  have heo : E+O = Fintype.card ι := by
    rw [← Finset.sum_add_distrib]
    have hpoint (i : ι) : ParityVariance.even (f i) + ParityVariance.odd (f i) = 1 := by
      unfold ParityVariance.even ParityVariance.odd; split <;> simp_all
    simp [hpoint,nsmul_eq_mul]
  have hp : (∑ i : ι, (1 - 2 * ParityVariance.odd (f i))) = E-O := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    change _ - 2*O = _
    omega
  have h0 : 4 * E * O ≤
      4*((Fintype.card ι : Int) * ∑ i, f i ^ 2) - 4*(∑ i, f i)^2 := by
    change E*O ≤ (Fintype.card ι : Int)*(∑ i, f i*f i) - (∑ i, f i)*(∑ i, f i) at h
    simp only [pow_two]
    linarith only [h]
  rw [hp, show (Fintype.card ι : Int)^2 - (E-O)^2 = 4*E*O by rw [← heo]; ring]
  exact h0

/-- A total parity variance inequality for the exact unnormalized
translation projection. The two projections are onto exactly the
same frequency slice. -/
theorem projected_variance (A : IndexedFlat P) (f : Word → Int)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2) :
    4*(Fintype.card P : Int)^2*(∑ x : Label, f x.val ^ 2) -
        4*(∑ x : Label, project A f x.val ^ 2) ≥
      16384*(Fintype.card P : Int)^2 -
        (∑ x : Label, project A parityPhase x.val ^ 2) := by
  have atX (x : Label) :
      4*((Fintype.card P : Int)*∑ p : P, f (xorWord x.val (A.shift p).val)^2) -
        4*project A f x.val ^ 2 ≥
      (Fintype.card P : Int)^2 - project A parityPhase x.val ^ 2 := by
    have h := sum_even_odd (fun p : P => f (xorWord x.val (A.shift p).val))
    have hpoint (p : P) : 1 - 2 * ParityVariance.odd (f (xorWord x.val (A.shift p).val)) =
        parityPhase (xorWord x.val (A.shift p).val) := by
      let a := xorWord x.val (A.shift p).val
      have ha : a ∈ labels := xor_mem _ _ x.property (A.shift p).property
      have hh := hpar a ha
      change 1 - 2 * ParityVariance.odd (f a) = parityPhase a
      unfold ParityVariance.odd parityPhase sgn
      rw [hh]
      by_cases he : w a % 2 = 0
      · simp [he]
      · have he' : w a % 2 = 1 := by omega
        simp [he,he']
    simpa only [project,hpoint] using h
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun x _ => atX x)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum] at h
  rw [Finset.sum_comm (s := (Finset.univ : Finset Label)) (t := (Finset.univ : Finset P))] at h
  have htr (p : P) :
      (∑ x : Label, f (xorWord x.val (A.shift p).val)^2) = ∑ x : Label, f x.val^2 :=
    summed_translate A (fun y => f y^2) p
  simp only [htr,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nat_card_label] at h
  have he : 4*((Fintype.card P : Int)*((Fintype.card P : Int)*(∑ x : Label, f x.val^2))) =
    4*(Fintype.card P : Int)^2*(∑ x : Label, f x.val^2) := by ring
  rw [he] at h
  exact h

noncomputable def inside [DecidableEq (P →+ Bit)] (A : IndexedFlat P) : Finset Label :=
  Finset.univ.filter (fun a => probe A a.val = 0)

noncomputable def outside [DecidableEq (P →+ Bit)] (A : IndexedFlat P) : Finset Label :=
  Finset.univ.filter (fun a => probe A a.val ≠ 0)

theorem project_sq_walsh [DecidableEq (P →+ Bit)] (A : IndexedFlat P) (f : Word → Int) :
    16384 * (∑ x : Label, project A f x.val ^ 2) =
      (Fintype.card P : Int)^2 * ∑ a ∈ inside A, walsh f a.val ^ 2 := by
  rw [← sum_sq_parseval]
  simp only [walsh_project,inside,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : probe A a.val = 0 <;> simp [h,mul_pow]

/-- Exact lower bound for the square mass beyond the annihilator.
Its normalized version is (1 - inside.card / 16384) / 4. -/
theorem affine_tail_raw [DecidableEq (P →+ Bit)] (A : IndexedFlat P) (f : Word → Int)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2) :
    16384 * (16384 - ((inside A).card : Int)) ≤
      4 * ∑ a ∈ outside A, walsh f a.val ^ 2 := by
  let d : Int := Fintype.card P
  have hd : 0 < d := Int.natCast_pos.mpr Fintype.card_pos
  have hpa := projected_variance A f hpar
  change 16384*d^2 - (∑ x : Label, project A parityPhase x.val ^ 2) ≤
    4*d^2*(∑ x : Label, f x.val ^ 2) - 4*(∑ x : Label, project A f x.val ^ 2) at hpa
  have hv (a : Label) : walsh parityPhase a.val ^ 2 = 16384 := by
    have h := bent_parity _ a.property
    change walsh parityPhase a.val = 128 ∨ walsh parityPhase a.val = -128 at h
    rcases h with h | h <;> rw [h] <;> decide
  have hsign :
      (∑ a ∈ inside A, walsh parityPhase a.val ^ 2) = 16384 * (inside A).card := by
    simp only [hv,Finset.sum_const,nsmul_eq_mul]
    ring
  have hsplit : (∑ a : Label, walsh f a.val ^ 2) =
      (∑ a ∈ inside A, walsh f a.val ^ 2) + (∑ a ∈ outside A, walsh f a.val ^ 2) := by
    unfold inside outside
    exact (Finset.sum_filter_add_sum_filter_not _ _ (fun a : Label => walsh f a.val ^ 2)).symm
  have hpF := project_sq_walsh A f
  have hpS := project_sq_walsh A parityPhase
  have hF := sum_sq_parseval f
  rw [hsign] at hpS
  rw [hsplit] at hF
  let E := ∑ a ∈ outside A, walsh f a.val ^ 2
  have hD : 16384 * (16384 - ((inside A).card : Int)) * d^2 ≤ (4*E)*d^2 := by
    have h1 := mul_le_mul_of_nonneg_left hpa (by decide : (0:Int) ≤ 16384)
    have h2 := congrArg (fun z : Int => z*(4*d^2)) hF
    change 16384 * (∑ x : Label, project A f x.val ^ 2) =
      d^2 * ∑ a ∈ inside A, walsh f a.val ^ 2 at hpF
    change 16384 * (∑ x : Label, project A parityPhase x.val ^ 2) =
      d^2 * (16384 * (inside A).card) at hpS
    change ((∑ a ∈ inside A, walsh f a.val ^ 2) + E) * (4*d^2) =
      (16384 * ∑ x : Label, f x.val ^ 2) * (4*d^2) at h2
    nlinarith only [h1,h2,hpF,hpS]
  exact le_of_mul_le_mul_right hD (pow_pos hd 2)

theorem affine_tail_at_least_fifteen_sixtyfourths [DecidableEq (P →+ Bit)]
    (A : IndexedFlat P) (f : Word → Int)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hA : (inside A).card ≤ 1024) :
    62914560 ≤ ∑ a ∈ outside A, walsh f a.val ^ 2 := by
  have h := affine_tail_raw A f hpar
  omega

theorem annihilator_card_mul [DecidableEq (P →+ Bit)] (A : IndexedFlat P) :
    (Fintype.card P : Int) * (inside A).card = 16384 := by
  classical
  let D : Word → Int := fun x => if x = FlatRemoval.origin then 1 else 0
  let d : Int := Fintype.card P
  have hd : 0 < d := Int.natCast_pos.mpr Fintype.card_pos
  have hD (a : Label) : walsh D a.val = 1 := by
    unfold D
    rw [walsh_spike _ FlatRemoval.origin_mem, FlatRemoval.chi_origin]
    decide
  have hP (x : Label) : project A D x.val ^ 2 = project A D x.val := by
    unfold project D
    have he (p : P) : xorWord x.val (A.shift p).val = FlatRemoval.origin ↔ x = A.shift p := by
      constructor
      · intro h
        apply Subtype.ext
        apply xor_bits_zero_eq _ _ ((mem_words_length x.property).trans (mem_words_length (A.shift p).property).symm)
        rw [h]
        decide
      · intro h
        rw [h]
        have hh (t : Word) : xorWord t t = List.replicate t.length false := by
          induction t with
          | nil => rfl
          | cons b t ih => cases b <;> simp [xorWord,ih,List.replicate_succ]
        rw [hh,mem_words_length (A.shift p).property]
        rfl
    simp only [he]
    by_cases h : ∃ p, x = A.shift p
    · obtain ⟨p,hp⟩ := h
      have hs : (∑ q : P, if x = A.shift q then (1 : Int) else 0) = 1 := by
        rw [Finset.sum_eq_single p]
        · simp [hp]
        · intro q _ hq
          exact if_neg (fun h => hq (A.shift_injective (h.symm.trans hp)))
        · simp
      rw [hs]
      decide
    · have hs (p : P) : x ≠ A.shift p := fun hp => h ⟨p,hp⟩
      simp [hs]
  have hSum : (∑ x : Label, project A D x.val) = d := by
    unfold project
    rw [Finset.sum_comm]
    simp only [summed_translate]
    have hh (x : Label) : D x.val = if x = ⟨FlatRemoval.origin, FlatRemoval.origin_mem⟩ then 1 else 0 := by
      unfold D
      let o : Label := ⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩
      change (if x.val = o.val then 1 else 0) = if x = o then 1 else 0
      by_cases hx : x = o
      · simp [hx]
      · have hv : x.val ≠ o.val := fun h => hx (Subtype.ext h)
        simp [hx,hv]
    simp [hh, d,nsmul_eq_mul]
  have h := project_sq_walsh A D
  simp only [hP,hSum,hD,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  have he : (16384 : Int)*d = (d*((inside A).card : Int))*d := by
    change 16384*d = d^2 * ((inside A).card : Int) at h
    calc
      _ = d^2 * ((inside A).card : Int) := h
      _ = _ := by ring
  exact (Int.eq_of_mul_eq_mul_right (ne_of_gt hd) he).symm

theorem affine_tail_from_large_annihilator [DecidableEq (P →+ Bit)]
    (A : IndexedFlat P) (f : Word → Int)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hP : 16 ≤ Fintype.card P) :
    62914560 ≤ ∑ a ∈ outside A, walsh f a.val ^ 2 := by
  apply affine_tail_at_least_fifteen_sixtyfourths A f hpar
  have h := annihilator_card_mul A
  have h' := mul_le_mul_of_nonneg_right (show (16 : Int) ≤ Fintype.card P by exact_mod_cast hP)
    (show (0:Int) ≤ (inside A).card by exact Int.natCast_nonneg _)
  omega

#print axioms annihilator_card_mul
#print axioms affine_tail_from_large_annihilator
#print axioms affine_tail_at_least_fifteen_sixtyfourths
#print axioms walsh_project
#print axioms projected_variance
end Zaremsky.TailProjection
