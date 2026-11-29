import ZaremskySliceSurplus

namespace Zaremsky.SliceEnlarge
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight

variable {W : Type*} [AddCommGroup W] [Fintype W]

/-- The three values on the nonzero points of a binary two-plane prescribe
an affine function on the whole plane. -/
theorem affine_interpolate (v : Bit × Bit → Bit) :
    ∃ (c : Bit) (L : (Bit × Bit) →+ Bit), ∀ y ≠ 0, v y = c + L y := by
  let v₁ := v (1,0)
  let v₂ := v (0,1)
  let v₃ := v (1,1)
  let c := v₁+v₂+v₃
  let L : (Bit × Bit) →+ Bit :=
    { toFun := fun y => (c+v₁)*y.1 + (c+v₂)*y.2
      map_zero' := by simp
      map_add' := by
        intro x y
        change (c+v₁)*(x.1+y.1)+(c+v₂)*(x.2+y.2) = _
        ring }
  refine ⟨c,L,?_⟩
  have hb (a : Bit) : a = 0 ∨ a = 1 := by revert a; decide
  rintro ⟨y,z⟩ hy
  rcases hb y with hy' | hy' <;> rcases hb z with hz' | hz' <;> subst y <;> subst z
  · exact (hy rfl).elim
  · change v₂ = c + ((c+v₁)*0+(c+v₂)*1)
    dsimp only [c]
    have h (a b c : Bit) : b = (a+b+c) + (((a+b+c)+a)*0+((a+b+c)+b)*1) := by
      revert a b c; decide
    exact h _ _ _
  · change v₁ = c + ((c+v₁)*1+(c+v₂)*0)
    dsimp only [c]
    have h (a b c : Bit) : a = (a+b+c) + (((a+b+c)+a)*1+((a+b+c)+b)*0) := by
      revert a b c; decide
    exact h _ _ _
  · change v₃ = c + ((c+v₁)*1+(c+v₂)*1)
    dsimp only [c]
    have h (a b c : Bit) : c = (a+b+c) + (((a+b+c)+a)*1+((a+b+c)+b)*1) := by
      revert a b c; decide
    exact h _ _ _

omit [Fintype W] in
/-- Three minimum slices with a common nonzero linear factor yield a
larger affine zero flat. The displayed center and additive map give the
flat without choosing a basis in the zero hyperplane of the factor. -/
theorem enlarge (f : W × (Bit × Bit) → Bit) (hz : ∀ x : W, f (x,0) = 0)
    (ℓ : W →+ Bit) (a : W) (ha : ℓ a = 1) (haa : a+a=0)
    (γ : (Bit × Bit) → Bit)
    (h : ∀ y ≠ 0, ∀ x : W, f (x,y) = 1 → ℓ x = γ y) :
    ∃ (b : W × (Bit × Bit)) (A : (ℓ.ker × (Bit × Bit)) →+ (W × (Bit × Bit))),
      Function.Injective A ∧ (∀ x, f (b+A x) = 0) := by
  obtain ⟨c,L,hL⟩ := affine_interpolate (fun y => γ y + 1)
  have hb (x : Bit) : x = 0 ∨ x = 1 := by revert x; decide
  have htwo (x : Bit) : x + x = 0 := by revert x; decide
  let σ : Bit →+ W :=
    { toFun := fun b => if b = 0 then 0 else a
      map_zero' := ite_eq_left rfl
      map_add' := by
        intro i j
        rcases hb i with hi | hi <;> rcases hb j with hj | hj <;>
          subst i <;> subst j <;> simp [show (1:Bit) ≠ 0 by decide,htwo,haa] }
  have hσ (b : Bit) : ℓ (σ b) = b := by
    rcases hb b with rfl | rfl
    · simp
    · simpa only [σ,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ite_eq_right (show (1:Bit) ≠ 0 by decide)] using ha
  let K : (ℓ.ker × (Bit × Bit)) →+ (W × (Bit × Bit)) :=
    { toFun := fun v => (v.1.val + σ (L v.2), v.2)
      map_zero' := by simp
      map_add' := by
        intro u v
        ext <;> simp only [Prod.fst_add,Prod.snd_add,map_add,AddSubgroup.coe_add]
        exact add_add_add_comm _ _ _ _ }
  refine ⟨(σ c,0),K,?_,?_⟩
  · intro u v h
    have hy := congrArg Prod.snd h
    change u.2 = v.2 at hy
    have hx := congrArg Prod.fst h
    change u.1.val+σ (L u.2) = v.1.val+σ (L v.2) at hx
    rw [hy,add_left_inj] at hx
    exact Prod.ext (Subtype.ext hx) hy
  · rintro ⟨x,y⟩
    change f (σ c + (x.val+σ (L y)),0+y) = 0
    rw [zero_add]
    by_cases hy : y=0
    · subst y
      exact hz _
    · rcases hb (f (σ c + (x.val+σ (L y)),y)) with hf | hf
      · exact hf
      · have H := h y hy _ hf
        have hx : ℓ x.val = 0 := x.property
        rw [map_add,map_add,hσ,hx,zero_add,hσ,← hL y hy] at H
        have ne (s : Bit) : s+1 ≠ s := by revert s; decide
        exact (ne _ H).elim

/-- If the common linear factor vanishes on the radicals of
minimum slices, the affine zero flat has exactly twice the old size. -/
theorem enlarge_minimal (f : W × (Bit × Bit) → Bit)
    (hz : ∀ x : W, f (x,0) = 0) (ℓ : W →+ Bit) (a : W)
    (ha : ℓ a = 1) (haa : a+a=0) (B : (Bit × Bit) → (W →+ (W →+ Bit)))
    (hB : ∀ y x t, B y t x = f (x+t,y)+f (x,y)+f (t,y)+f (0,y))
    (hm : ∀ y ≠ 0, 4 * weight (fun x => f (x,y)) = Fintype.card W)
    (hR : ∀ y ≠ 0, ∀ x ∈ (B y).ker, ℓ x = 0) :
    ∃ (b : W × (Bit × Bit)) (A : (ℓ.ker × (Bit × Bit)) →+ (W × (Bit × Bit))),
      Function.Injective A ∧ (∀ x, f (b+A x) = 0) ∧
      Nat.card (ℓ.ker × (Bit × Bit)) = 2 * Nat.card W := by
  classical
  have H (y : Bit × Bit) : ∃ γ : Bit, ∀ x, f (x,y) = 1 → ℓ x = γ := by
    by_cases hy : y=0
    · subst y
      exact ⟨0, fun x h => by simp [hz x,show (0:Bit) ≠ 1 by decide] at h⟩
    · obtain ⟨b,_,hb,_⟩ := min_coset (fun x : W => f (x,y)) (B y) (hB y) (hm y hy)
      refine ⟨ℓ b,fun x hx => ?_⟩
      have hx' := hR y hy (x-b) ((hb x).mp hx)
      rw [map_sub,sub_eq_zero] at hx'
      exact hx'
  choose γ hγ using H
  obtain ⟨b,A,hA,hf⟩ := enlarge f hz ℓ a ha haa γ (fun y _ => hγ y)
  refine ⟨b,A,hA,hf,?_⟩
  have hsur : Function.Surjective ℓ := by
    intro v
    have hb (v : Bit) : v = 0 ∨ v = 1 := by revert v; decide
    rcases hb v with rfl | rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨a,ha⟩
  have hi : ℓ.ker.index = 2 := by
    rw [AddSubgroup.index_ker ℓ,AddMonoidHom.range_eq_top.mpr hsur]
    rw [AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]
  have hk := ℓ.ker.card_mul_index
  rw [hi] at hk
  have hbits : Nat.card (Bit × Bit) = 4 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]
  rw [Nat.card_prod,hbits,← hk]
  omega

#print axioms enlarge
#print axioms enlarge_minimal
end Zaremsky.SliceEnlarge
