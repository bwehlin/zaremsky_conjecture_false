import ZaremskyResidualSamples

/-! Exact mass-two affine baselines, indexed by their direction group. -/
namespace Zaremsky.AffineBaseline

open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.ResidualSamples

abbrev Bit := ZMod 2

def phase (a : Bit) : Int := if a = 0 then 1 else -1

private theorem phase_add (a b : Bit) : phase (a+b) = phase a * phase b := by
  revert a b
  decide

private theorem phase_inj : Function.Injective phase := by
  change ∀ a b, phase a = phase b → a = b
  decide

private theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : phase a = -1 := ite_eq_right ha

def toBit (b : Bool) : Bit := if b then 1 else 0

private theorem phase_toBit (b : Bool) : phase (toBit b) = sgn b := by cases b <;> decide

variable (P : Type*) [AddCommGroup P]

/-- The shift ranges over a linear subgroup of Walsh frequencies. -/
structure IndexedFlat where
  center : Label
  shift : P → Label
  shift_zero : (shift 0).val = FlatRemoval.origin
  shift_add : ∀ p q, (shift (p+q)).val = xorWord (shift p).val (shift q).val
  shift_injective : Function.Injective shift

variable {P}

def point (A : IndexedFlat P) (p : P) : Label :=
  ⟨xorWord A.center.val (A.shift p).val, xor_mem _ _ A.center.property (A.shift p).property⟩

private theorem chi_xor_right (x a b : Word) (h : a.length = b.length) :
    χ x (xorWord a b) = χ x a * χ x b := by
  rw [chi_symm, chi_xorWord x a b h, chi_symm a x, chi_symm b x]

/-- Linear part of a character restricted to the flat. -/
def probe (A : IndexedFlat P) (x : Word) : P →+ Bit where
  toFun p := toBit (dot x (A.shift p).val)
  map_zero' := by
    apply phase_inj
    change phase (toBit (dot x (A.shift 0).val)) = phase 0
    rw [phase_toBit, A.shift_zero]
    exact FlatRemoval.chi_origin x
  map_add' p q := by
    apply phase_inj
    change phase (toBit (dot x (A.shift (p+q)).val)) = phase (_+_)
    rw [phase_add, phase_toBit, phase_toBit, phase_toBit, A.shift_add]
    exact chi_xor_right x _ _ ((mem_words_length (A.shift p).property).trans
      (mem_words_length (A.shift q).property).symm)

theorem probe_xor (A : IndexedFlat P) (x y : Word) (h : x.length = y.length) :
    probe A (xorWord x y) = probe A x + probe A y := by
  ext p
  apply phase_inj
  change phase (toBit (dot (xorWord x y) (A.shift p).val)) =
    phase (toBit (dot x (A.shift p).val) + toBit (dot y (A.shift p).val))
  simp only [phase_add, phase_toBit]
  exact chi_xorWord _ _ _ h

private theorem chi_point (A : IndexedFlat P) (x : Word) (p : P) :
    χ x (point A p).val = χ x A.center.val * phase (probe A x p) := by
  rw [show (point A p).val = xorWord A.center.val (A.shift p).val from rfl,
    chi_xor_right _ _ _ ((mem_words_length A.center.property).trans
      (mem_words_length (A.shift p).property).symm)]
  rw [show phase (probe A x p) = χ x (A.shift p).val from phase_toBit _]

theorem phase_sum [Fintype P] [DecidableEq (P →+ Bit)] (v : P →+ Bit) :
    (∑ p, phase (v p)) = if v = 0 then (Fintype.card P : Int) else 0 := by
  classical
  by_cases hz : v = 0
  · simp [hz, phase]
  · rw [ite_eq_right hz]
    have he : ∃ q, v q ≠ 0 := by
      by_contra! h
      exact hz (AddMonoidHom.ext h)
    obtain ⟨q,hq⟩ := he
    have hh := Fintype.sum_equiv (Equiv.addRight q)
      (fun p => phase (v (p+q))) (fun p => phase (v p)) (fun _ => rfl)
    simp only [map_add, phase_add, bit_nonzero _ hq,
      mul_neg_one, Finset.sum_neg_distrib] at hh
    omega

noncomputable def physical (A : IndexedFlat P) (x : Word) : Int := by
  classical
  exact if probe A x = 0 then 2 * χ x A.center.val else 0

theorem physical_even (A : IndexedFlat P) (x : Word) : physical A x % 2 = 0 := by
  unfold physical
  split <;> omega

theorem physical_origin (A : IndexedFlat P) : physical A FlatRemoval.origin = 2 := by
  have h (x : Word) : χ FlatRemoval.origin x = 1 :=
    (chi_symm _ _).trans (FlatRemoval.chi_origin x)
  have hv : probe A FlatRemoval.origin = 0 := by
    ext p
    apply phase_inj
    change phase (toBit (dot FlatRemoval.origin (A.shift p).val)) = phase 0
    rw [phase_toBit]
    exact h _
  simp [physical, hv, h]

theorem point_sum [Fintype P] (A : IndexedFlat P) (x : Word) :
    2 * (∑ p, χ x (point A p).val) = (Fintype.card P : Int) * physical A x := by
  classical
  simp only [chi_point, ← Finset.mul_sum, phase_sum, physical]
  split
  · ring
  · simp

/-- The raw spectrum of the mass-two affine baseline places the same
integer mass at every point of the affine flat (sum-of-spikes form).
The scaling hypothesis means the direction-group order divides 32768. -/
theorem raw_baseline [Fintype P] (A : IndexedFlat P) (k : Int)
    (hk : k * (Fintype.card P : Int) = 32768) (x : Word) (hx : x ∈ labels) :
    walsh (physical A) x = ∑ p : P, if x = (point A p).val then k else 0 := by
  classical
  let raw (a : Word) : Int := ∑ p : P, if a = (point A p).val then k else 0
  have htrans (a : Word) : walsh raw a = k * ∑ p : P, χ a (point A p).val := by
    change ((labels.map (fun y => raw y * χ a y)).sum) = _
    rw [← sum_labels (fun y => raw y * χ a y)]
    simp only [raw, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [sum_labels (fun y => (if y = (point A p).val then k else 0) * χ a y)]
    exact walsh_spike _ (point A p).property k a
  have hpoint (a : Word) : walsh raw a = 16384 * physical A a := by
    rw [htrans]
    have h := congrArg (fun z : Int => k * z) (point_sum A a)
    have h' : 2 * (k * ∑ p : P, χ a (point A p).val) = 32768 * physical A a := by
      calc
       _ = k * (2 * ∑ p : P, χ a (point A p).val) := by ring
       _ = k * ((Fintype.card P : Int) * physical A a) := h
       _ = _ := by rw [← mul_assoc, hk]
    omega
  have hi := walsh_involution raw x hx
  have he : walsh (walsh raw) x = 16384 * walsh (physical A) x := by
    change (labels.map (fun a => walsh raw a * χ x a)).sum =
      16384 * (labels.map (fun a => physical A a * χ x a)).sum
    simp only [hpoint]
    rw [← sum_labels (fun a => (16384 * physical A a) * χ x a)]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_labels (fun a => physical A a * χ x a)]
  rw [he] at hi
  exact Int.eq_of_mul_eq_mul_left (by decide : (16384 : Int) ≠ 0) hi

variable {I : Type*}

def baseSign (A : IndexedFlat P) (u : I → Word) (s : Int) (i : I) : Int :=
  s * χ (u i) A.center.val

theorem baseSign_sq (A : IndexedFlat P) (u : I → Word) (s : Int) (hs : s*s = 1) (i : I) :
    baseSign A u s i * baseSign A u s i = 1 := by
  unfold baseSign
  rw [mul_mul_mul_comm, hs, chi_sq, mul_one]

theorem first_moment [DecidableEq (P →+ Bit)] (A : IndexedFlat P) (u : I → Word) (s : Int) (i : I) :
    s * physical A (u i) =
      if probe A (u i) = 0 then 2 * baseSign A u s i else 0 := by
  classical
  by_cases h : probe A (u i) = 0
  · simp only [physical, ite_eq_left h, baseSign]; ring
  · simp [physical, h]

theorem triple_probe (A : IndexedFlat P) (u : I → Word) (hu : ∀ i, u i ∈ labels) (i j k : I) :
    probe A (triple u i j k) = 0 ↔ probe A (u k) = probe A (u i) + probe A (u j) := by
  unfold triple
  rw [probe_xor _ _ _ ((mem_words_length (xor_mem _ _ (hu i) (hu j))).trans
      (mem_words_length (hu k)).symm),
    probe_xor _ _ _ ((mem_words_length (hu i)).trans (mem_words_length (hu j)).symm)]
  have hb : ∀ a b : Bit, a + b = 0 ↔ b = a := by decide
  constructor
  · intro h
    ext p
    apply (hb _ _).mp
    exact congrArg (fun z : P →+ Bit => z p) h
  · intro h
    ext p
    apply (hb _ _).mpr
    exact congrArg (fun z : P →+ Bit => z p) h

theorem third_moment [DecidableEq (P →+ Bit)] (A : IndexedFlat P) (u : I → Word) (hu : ∀ i, u i ∈ labels)
    (s : Int) (hs : s*s = 1) (i j k : I) :
    s * physical A (triple u i j k) =
      if probe A (u k) = probe A (u i) + probe A (u j) then
        2 * baseSign A u s i * baseSign A u s j * baseSign A u s k else 0 := by
  classical
  by_cases h : probe A (u k) = probe A (u i) + probe A (u j)
  · simp only [physical, ite_eq_left h, ite_eq_left ((triple_probe A u hu i j k).mpr h),
      chi_triple u hu, baseSign]
    calc
      _ = (s*s) * (2*s * χ (u i) A.center.val * χ (u j) A.center.val * χ (u k) A.center.val) := by
        rw [hs, one_mul]; ring
      _ = _ := by ring
  · simp [physical, h, triple_probe A u hu]

/-- No moment hypotheses for the removed measure remain; both follow
from its affine parameterization. Only normalized moments of the capped
candidate still enter explicitly. -/
theorem affine_residual_pair_equations [Fintype I] (A : IndexedFlat P)
    (f : Word → Int) (hf : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hdom : ∀ a ∈ labels, walsh (physical A) a ≤ walsh f a)
    (u : I → Word) (hu : ∀ i, u i ∈ labels)
    (s : Int) (hs : s*s = 1)
    (hfirst : ∀ i, s * f (u i) = 1)
    (hthird : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → f (triple u i j k) = 0)
    (l : I → Contraction.T)
    (hker : ∀ a : Slot (fun x => f x - physical A x),
      (∑ i, signSample _ u s a i * l i) = 0) :
    haveI := Classical.decEq (P →+ Bit)
    Contraction.PairEquations (fun i => probe A (u i)) (fun i => (baseSign A u s i : Contraction.T)) l := by
  classical
  exact residual_pair_equations f (physical A) hf (physical_origin A) hpar
    (fun a _ => physical_even A a) hdom u hu s hs _ _ (baseSign_sq A u s hs)
    hfirst hthird (first_moment A u s)
    (fun i j k _ _ _ => third_moment A u hu s hs i j k) l hker

#print axioms probe_xor
#print axioms raw_baseline
#print axioms affine_residual_pair_equations

end Zaremsky.AffineBaseline
