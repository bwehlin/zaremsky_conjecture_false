import ZaremskyNormBarrier
import ZaremskyAffineBaseline

namespace Zaremsky.TwoFlatObstruction
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.Fourier Zaremsky.DiagonalFour
open Zaremsky.WalshNorm Zaremsky.ResidualSamples

variable {P Q : Type*} [AddCommGroup P] [AddCommGroup Q] [Fintype P] [Fintype Q]

private theorem xor_comm (x y : Word) : xorWord x y = xorWord y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih =>
    cases y with
    | nil => rfl
    | cons b y => cases a <;> cases b <;> simp [xorWord,ih]

omit [Fintype P] in
theorem point_inj (A : IndexedFlat P) : Function.Injective (point A) := by
  have h (p : P) : point A p = xorEquiv A.center (A.shift p) := by
    apply Subtype.ext
    exact xor_comm _ _
  intro p q he
  rw [h,h] at he
  exact A.shift_injective ((xorEquiv A.center).injective he)

noncomputable def points (A : IndexedFlat P) : Finset Label :=
  Finset.univ.map ⟨point A,point_inj A⟩

theorem raw_indicator (A : IndexedFlat P) (k : Int)
    (hk : k * (Fintype.card P : Int) = 32768) (a : Label) :
    walsh (physical A) a.val = if a ∈ points A then k else 0 := by
  classical
  rw [raw_baseline A k hk _ a.property]
  by_cases he : a ∈ points A
  · rw [if_pos he]
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp he
    change point A p = a at hp
    rw [Finset.sum_eq_single p]
    · rw [if_pos (congrArg Subtype.val hp.symm)]
    · intro q _ hne
      apply if_neg
      intro H
      exact hne (point_inj A ((Subtype.ext H).symm.trans hp.symm))
    · simp
  · rw [if_neg he]
    have hh (p : P) : a.val ≠ (point A p).val := by
      intro h
      apply he
      exact Finset.mem_map.mpr ⟨p,Finset.mem_univ _,(Subtype.ext h).symm⟩
    simp [hh]

/-- If a nonnegative mass-six spectrum pays at least one flat's mass
on the symmetric difference, and the intersection can cost at most
half a unit, the integral bent-parity lift is impossible. -/
theorem impossible (F : Word → Int) (A : IndexedFlat P) (B : IndexedFlat Q) (k : Int)
    (hk : 0 ≤ k) (hA : k * (Fintype.card P : Int) = 32768)
    (hB : k * (Fintype.card Q : Int) = 32768)
    (hI : 2*k*((points A ∩ points B).card : Int) ≤ 8192)
    (h0 : F FlatRemoval.origin = 6)
    (hp : ∀ a ∈ labels, 0 ≤ walsh F a)
    (hpar : ∀ a ∈ labels, F a % 2 = w a % 2)
    (hcost : ∀ a : Label, (a ∈ points A ↔ a ∉ points B) → k ≤ walsh F a.val) :
    False := by
  classical
  let G (x : Word) := F x-physical A x-physical B x
  have hn (a : Label) :
      |walsh G a.val| ≤ walsh G a.val + (if a ∈ points A ∩ points B then 4*k else 0) := by
    change |walsh (fun x => F x-physical A x-physical B x) a.val| ≤ _
    have hW : walsh G a.val = walsh F a.val -
        (if a ∈ points A then k else 0) - (if a ∈ points B then k else 0) := by
      unfold G
      rw [walsh_sub _ _ _ a.property,walsh_sub _ _ _ a.property,
        raw_indicator A k hA,raw_indicator B k hB]
    change |walsh G a.val| ≤ _
    have ha := hp a.val a.property
    by_cases h₁ : a ∈ points A <;> by_cases h₂ : a ∈ points B
    · simp only [hW,h₁,h₂,Finset.mem_inter,if_true,and_self]
      rw [abs_le]
      constructor <;> omega
    · have hc := hcost a (by simp [h₁,h₂])
      simp only [hW,h₁,h₂,Finset.mem_inter,if_true,if_false,not_false_eq_true,and_false,sub_zero,add_zero]
      rw [abs_of_nonneg (by omega)]
    · have hc := hcost a (by simp [h₁,h₂])
      simp only [hW,h₁,h₂,Finset.mem_inter,if_true,if_false,not_false_eq_true,false_and,sub_zero,add_zero]
      rw [abs_of_nonneg (by omega)]
    · simp [hW,h₁,h₂,abs_of_nonneg ha]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Label)) (fun a _ => hn a)
  simp only [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at hsum
  have he : (Finset.univ.filter (· ∈ points A ∩ points B)) = points A ∩ points B := by
    ext a; simp
  rw [he] at hsum
  have hG : G FlatRemoval.origin = 2 := by
    unfold G
    rw [h0,physical_origin,physical_origin]
    decide
  have hmass : (∑ a : Label, walsh G a.val) = 32768 := by
    rw [sum_labels]
    change S labels (walsh G) = _
    rw [total_raw_mass_diagonal]
    change 16384*G FlatRemoval.origin = 32768
    rw [hG]
    decide
  rw [hmass] at hsum
  have hI' : (((points A ∩ points B).card : Int) * (4*k)) ≤ 16384 := by
    have h := mul_le_mul_of_nonneg_left hI (show (0:Int) ≤ 2 by decide)
    calc
      _ = 2*(2*k*((points A ∩ points B).card : Int)) := by ring
      _ ≤ 16384 := h
  have hGN : rawNorm G ≤ 49152 := by
    change rawNorm G ≤ _ at hsum
    omega
  apply NormBarrier.norm_three_impossible G _ hGN
  intro a ha
  have hpA := physical_even A a
  have hpB := physical_even B a
  have h := hpar a ha
  unfold G
  omega

#print axioms impossible
end Zaremsky.TwoFlatObstruction
