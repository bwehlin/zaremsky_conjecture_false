import ZaremskyFourier

/-! The high-denominator reduction under the no-mass-two-flat
lemma, stated precisely for the only two kinds of flats needed here. -/
namespace Zaremsky.Fourier

def NoUniformOrHyperplaneRemoval (f : Word → Int) : Prop :=
  (¬ ∀ g ∈ labels, 2 ≤ walsh f g) ∧
    ∀ (b : Int) (cs : List Int), cs.length = 14 →
      (∃ c ∈ cs, c % 2 = 1) →
      ¬ ∀ g ∈ labels, (b + bitLinear cs g) % 2 = 1 → 4 ≤ walsh f g

private theorem bitLinear_even (cs : List Int) (x : Word)
    (h : ∀ c ∈ cs, c % 2 = 0) : bitLinear cs x % 2 = 0 := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    cases x with
    | nil => rfl
    | cons a x =>
      have hc := h c (by simp)
      have ht := ih x (fun t ht => h t (List.mem_cons_of_mem _ ht))
      cases a <;> simp only [bitLinear, Bool.false_eq_true, if_false, Bool.true_eq,
        if_true] <;> omega

/-- With no removable whole spectrum or hyperplane of mass two,
every raw Walsh coefficient is divisible by eight. Thus the
least dyadic denominator of the normalized coefficients is at most
2¹¹, rather than 2¹⁴. -/
theorem high_denominators_excluded (f : Word → Int)
    (hpar : ∀ x ∈ labels, f x % 2 = w x % 2)
    (hpos : ∀ g ∈ labels, 0 ≤ walsh f g)
    (hremove : NoUniformOrHyperplaneRemoval f) :
    ∀ g ∈ labels, walsh f g % 8 = 0 := by
  let a : Word → Int := fun g => walsh f g / 2
  have ha : ∀ g ∈ labels, walsh f g = 2 * a g := by
    intro g hg
    have he := raw_walsh_even f hpar g hg
    dsimp [a]
    omega
  have h4 : ∀ g ∈ labels, walsh f g % 4 = 0 := by
    intro g hg
    by_cases h : a g % 2 = 1
    · exact False.elim (hremove.1 (denominator13_mass_two_baseline f a hpar ha hpos ⟨g,hg,h⟩))
    · have hh := ha g hg
      omega
  let c4 : Word → Int := fun g => walsh f g / 4
  have hc4 : ∀ g ∈ labels, walsh f g = 4 * c4 g := by
    intro g hg
    have he := h4 g hg
    dsimp [c4]
    omega
  obtain ⟨b, cs, hcs, hmask⟩ := denominator12_affine_mask f c4 hpar hc4
  intro g hg
  by_cases ho : c4 g % 2 = 1
  · have hcover : ∀ t ∈ labels, (b + bitLinear cs t) % 2 = 1 → 4 ≤ walsh f t := by
      intro t ht hodd
      have hp := hpos t ht
      have h := hmask t ht
      rw [hc4 t ht] at hp ⊢
      omega
    by_cases hlin : ∃ c ∈ cs, c % 2 = 1
    · exact False.elim (hremove.2 b cs hcs hlin hcover)
    · have he : ∀ c ∈ cs, c % 2 = 0 := by
        intro c hmem
        have hne : c % 2 ≠ 1 := fun h => hlin ⟨c,hmem,h⟩
        omega
      have hbg := hmask g hg
      have hzg := bitLinear_even cs g he
      apply False.elim
      apply hremove.1
      intro t ht
      have hzt := bitLinear_even cs t he
      have hodd : (b + bitLinear cs t) % 2 = 1 := by omega
      have hh := hcover t ht hodd
      omega
  · have hh := hc4 g hg
    omega

#print axioms high_denominators_excluded
end Zaremsky.Fourier
