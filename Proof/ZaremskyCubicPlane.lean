import ZaremskyRankTwoPolar

namespace Zaremsky.CubicPlane
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices

variable {W : Type*} [AddCommGroup W] [Fintype W]

/-- A two-plane of minimal nonzero slices of a cubic through a zero
slice produces a zero flat of twice the size. -/
theorem double_zero_flat (f : W × (Bit × Bit) → Bit)
    (hf : degree 3 f) (hz : ∀ x, f (x,0) = 0) (he : ∀ x : W, x+x=0)
    (hm : ∀ y ≠ 0, 4 * weight (fun x => f (x,y)) = Fintype.card W) :
    ∃ (l : W →+ Bit) (b : W × (Bit × Bit))
      (A : (l.ker × (Bit × Bit)) →+ (W × (Bit × Bit))),
      Function.Injective A ∧ (∀ x, f (b+A x) = 0) ∧
      Nat.card (l.ker × (Bit × Bit)) = 2 * Nat.card W := by
  classical
  let Y := Bit × Bit
  let s : Y := (1,0)
  let t : Y := (0,1)
  obtain ⟨P,hP⟩ := slice_polar_add hf (AddMonoidHom.inl W Y) 0
    (fun x => by simpa using hz x)
  let B : Y →+ RankTwoPolar.Form W := P.comp (AddMonoidHom.inr W Y)
  have hB (y : Y) (x z : W) :
      B y z x = f (x+z,y)+f (x,y)+f (z,y)+f (0,y) := by
    change P (0,y) z x = _
    have h := hP (0,y) x z
    change P (0,y) z x = f (0+(x+z,0)+(0,y)) + f (0+(x,0)+(0,y)) +
      f (0+(z,0)+(0,y)) + f (0+(0,y)) at h
    simpa only [zero_add, Prod.mk_add_mk,add_zero] using h
  have hAlt (y : Y) (x : W) : B y x x = 0 := by
    rw [hB,he]
    have h (a b : Bit) : a+b+b+a=0 := by revert a b; decide
    exact h _ _
  have hn (y : Y) (hy : y ≠ 0) : (B y).ker.index = 4 :=
    (min_coset (fun x : W => f (x,y)) (B y) (hB y) (hm y hy)).choose_spec.2.2
  have hst : B (s+t) = B s + B t := B.map_add _ _
  obtain ⟨l,hl,hs,ht,hst'⟩ := RankTwoPolar.common (B s) (B t) (hAlt s) (hAlt t)
    (hn s (by decide)) (hn t (by decide)) (hst ▸ hn (s+t) (by decide))
  have H (y : Y) (hy : y ≠ 0) : ∀ x ∈ (B y).ker, l x = 0 := by
    have cases_y : ∀ y : Bit × Bit, y = 0 ∨ y=s ∨ y=t ∨ y=s+t := by
      change ∀ y : Bit × Bit, y = 0 ∨ y=(1,0) ∨ y=(0,1) ∨ y=(1,0)+(0,1)
      decide
    rcases cases_y y with h | h | h | h
    · exact (hy h).elim
    · rwa [h]
    · rwa [h]
    · rwa [h,hst]
  have hval : ∃ a, l a = 1 := by
    by_contra! h
    apply hl
    ext x
    have hh (b : Bit) : b=0 ∨ b=1 := by revert b; decide
    exact (hh _).resolve_right (h x)
  obtain ⟨a,ha⟩ := hval
  obtain ⟨b,A,h⟩ := SliceEnlarge.enlarge_minimal f hz l a ha (he a) B hB hm H
  exact ⟨l,b,A,h⟩

#print axioms double_zero_flat
end Zaremsky.CubicPlane

namespace Zaremsky.CubicPlane
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices

variable {W Y : Type*} [AddCommGroup W] [Fintype W] [AddCommGroup Y] [Fintype Y]

omit [Fintype Y] in
def onBit (a : Y) (ha : a+a=0) : Bit →+ Y :=
  { toFun := fun b => if b=0 then 0 else a
    map_zero' := ite_eq_left rfl
    map_add' := by
      intro i j
      have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
      rcases hb i with rfl | rfl <;> rcases hb j with rfl | rfl <;>
        simp [ha, show (1:Bit) ≠ 0 by decide, show (1:Bit)+1=0 by decide] }

omit [AddCommGroup Y] in
theorem exists_outside (T : Finset Y) (h : T.card < Fintype.card Y) :
    ∃ y : Y, y ∉ T := by
  classical
  by_contra! h'
  have hsub : (Finset.univ : Finset Y) ⊆ T := fun y _ => h' y
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hle
  omega

/-- In an elementary binary group of order greater than four, a
two-plane can avoid any prescribed nonzero point. -/
theorem plane_avoiding (he : ∀ y : Y, y+y=0) (hy : 4 < Fintype.card Y) (c : Y) :
    ∃ P : (Bit × Bit) →+ Y, Function.Injective P ∧
      (∀ j ≠ 0, P j ≠ c) := by
  classical
  obtain ⟨a,ha⟩ := exists_outside ({0,c} : Finset Y) (by
    have h : ({0,c} : Finset Y).card ≤ 2 := by
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  obtain ⟨b,hb⟩ := exists_outside ({0,c,a,a+c} : Finset Y) (by
    have h : ({0,c,a,a+c} : Finset Y).card ≤ 4 := calc
      _ ≤ ({c,a,a+c} : Finset Y).card + 1 := Finset.card_insert_le _ _
      _ ≤ (({a,a+c} : Finset Y).card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
      _ ≤ 4 := by
        have h : ({a,a+c} : Finset Y).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb
  let P : (Bit × Bit) →+ Y :=
    (onBit a (he a)).comp (AddMonoidHom.fst Bit Bit) +
      (onBit b (he b)).comp (AddMonoidHom.snd Bit Bit)
  have hcases : ∀ j : Bit × Bit, j=0 ∨ j=(1,0) ∨ j=(0,1) ∨ j=(1,1) := by decide
  have h1 : P (1,0) = a := by change (if (1:Bit)=0 then 0 else a) + (if (0:Bit)=0 then 0 else b) = a; simp [show (1:Bit) ≠ 0 by decide]
  have h2 : P (0,1) = b := by change (if (0:Bit)=0 then 0 else a) + (if (1:Bit)=0 then 0 else b) = b; simp [show (1:Bit) ≠ 0 by decide]
  have h3 : P (1,1) = a+b := by change (if (1:Bit)=0 then 0 else a) + (if (1:Bit)=0 then 0 else b) = a+b; simp [show (1:Bit) ≠ 0 by decide]
  have hcancel (z r : Y) (h : a+z=r) : z=a+r := by
    rw [← h,← add_assoc,he a,zero_add]
  have hker (x : Bit × Bit) (hx : P x = 0) : x = 0 := by
    rcases hcases x with h | h | h | h
    · exact h
    · rw [h,h1] at hx
      exact (ha.1 hx).elim
    · rw [h,h2] at hx
      exact (hb.1 hx).elim
    · rw [h,h3] at hx
      exact (hb.2.2.1 ((hcancel b 0 hx).trans (add_zero a))).elim
  refine ⟨P,?_,?_⟩
  · intro x y h
    have he := hker (x-y) (by rw [map_sub,h,sub_self])
    exact sub_eq_zero.mp he
  · intro j hj h
    rcases hcases j with he | he | he | he
    · exact hj he
    · rw [he,h1] at h
      exact ha.2 h
    · rw [he,h2] at h
      exact hb.2.1 h
    · rw [he,h3] at h
      exact hb.2.2.2 (hcancel b c h)

/-- No affine zero flat is larger than the base slice in these coordinates. -/
def IsMaximalZero (f : W × Y → Bit) : Prop :=
  ∀ D : AddSubgroup (W × Y), ∀ b : W × Y, (∀ x : D, f (b+x.val) = 0) →
    Nat.card D ≤ Nat.card W

omit [Fintype W] [Fintype Y] in
theorem maximal_bound {f : W × Y → Bit} (hm : IsMaximalZero f)
    {U : Type*} [AddCommGroup U] (A : U →+ (W × Y))
    (ha : Function.Injective A) (b : W × Y) (hzero : ∀ u, f (b+A u) = 0) :
    Nat.card U ≤ Nat.card W := by
  let E : U ≃ A.range := Equiv.ofBijective (fun x => ⟨A x,⟨x,rfl⟩⟩) ⟨
    fun _ _ h => ha (congrArg Subtype.val h), by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩⟩
  rw [Nat.card_congr E]
  apply hm A.range b
  rintro ⟨_,x,rfl⟩
  exact hzero x

omit [Fintype Y] in
theorem slice_ne_zero {f : W × Y → Bit} (hm : IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ y : Y, y+y=0)
    (y : Y) (hy : y ≠ 0) : 0 < weight (fun x : W => f (x,y)) := by
  classical
  by_contra! h
  have hg (x : W) : f (x,y) = 0 := by
    have hw (v : Bit) : v=0 ∨ v=1 := by revert v; decide
    apply (hw _).resolve_right
    intro H
    exact (Nat.not_lt_of_ge h) (Finset.card_pos.mpr ⟨x,by simp [H]⟩)
  let P := onBit y (he y)
  have hp (a : Bit) : a=0 ∨ a=1 := by revert a; decide
  have hPi : Function.Injective P := by
    intro a b h
    rcases hp a with rfl | rfl <;> rcases hp b with rfl | rfl <;> try rfl
    · change (if (0:Bit)=0 then 0 else y) = (if (1:Bit)=0 then 0 else y) at h
      simp [show (1:Bit) ≠ 0 by decide] at h
      exact (hy h.symm).elim
    · change (if (1:Bit)=0 then 0 else y) = (if (0:Bit)=0 then 0 else y) at h
      simp [show (1:Bit) ≠ 0 by decide,hy] at h
  let A : (W × Bit) →+ (W × Y) :=
    { toFun := fun v => (v.1,P v.2), map_zero' := by simp, map_add' := by simp }
  have ha : Function.Injective A := by
    intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (hPi h2)
  have hw := maximal_bound hm A ha 0 (by
    rintro ⟨x,j⟩
    change f (0+(x,P j)) = 0
    rw [zero_add]
    rcases hp j with rfl | rfl
    · rw [map_zero]; exact hz _
    · change f (x,if (1:Bit)=0 then 0 else y) = 0
      simpa only [ite_eq_right (show (1:Bit) ≠ 0 by decide)] using hg x)
  rw [Nat.card_prod,show Nat.card Bit = 2 by rw [Nat.card_eq_fintype_card,ZMod.card]] at hw
  have hn : 0 < Nat.card W := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  omega

omit [Fintype Y] in
theorem plane_contradicts {f : W × Y → Bit} (hf : degree 3 f) (hm : IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0)
    (P : (Bit × Bit) →+ Y) (hP : Function.Injective P)
    (hw : ∀ j ≠ 0, 4 * weight (fun x : W => f (x,P j)) = Fintype.card W) : False := by
  let A : (W × (Bit × Bit)) →+ (W × Y) :=
    { toFun := fun xi => (xi.1,P xi.2), map_zero' := by simp, map_add' := by simp }
  have ha : Function.Injective A := by
    intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (hP h2)
  let g : W × (Bit × Bit) → Bit := fun x => f (A x)
  have hg : degree 3 g := by simpa only [zero_add] using degree_affine_pull 3 hf A 0
  have hgz (x : W) : g (x,0) = 0 := by change f (x,P 0)=0; rw [map_zero]; exact hz x
  obtain ⟨l,b,B,hi,hzero,hcard⟩ := double_zero_flat g hg hgz he hw
  have hh := maximal_bound hm (A.comp B) (ha.comp hi) (A b) (by
    intro x
    change f (A b + A (B x)) = 0
    rw [← map_add]
    exact hzero x)
  rw [hcard] at hh
  have hn : 0 < Nat.card W := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  omega

/-- At weight below a quarter, a maximal zero slice of a cubic has
at most four parallel translates: its codimension is at most two. -/
theorem maximal_codimension_le_two (n : Nat) (hn : Fintype.card W = 2^n)
    (f : W × Y → Bit) (hf : degree 3 f) (hm : IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0) (he' : ∀ y : Y, y+y=0)
    (hs : 4 * weight f < Fintype.card W * Fintype.card Y) : Fintype.card Y ≤ 4 := by
  classical
  by_contra! hy
  let M (y : Y) : Prop := 4 * weight (fun x : W => f (x,y)) = Fintype.card W
  have hgap := (SliceSurplus.at_most_one n hn f hf hz (slice_ne_zero hm hz he') hs).2
  have h : ∃ c : Y, ∀ y : Y, y ≠ 0 → y ≠ c → M y := by
    by_cases H : ∃ c : Y, c ≠ 0 ∧ ¬ M c
    · obtain ⟨c,hc,ha⟩ := H
      exact ⟨c,fun y hy hne => (hgap y c hy hc hne).resolve_right ha⟩
    · push Not at H
      exact ⟨0,fun y hy _ => H y hy⟩
  obtain ⟨c,hc⟩ := h
  obtain ⟨P,hP,hPc⟩ := plane_avoiding he' hy c
  exact plane_contradicts hf hm hz he P hP (fun j hj => hc (P j)
    (fun H => hj (hP (H.trans (map_zero P).symm))) (hPc j hj))

/-- When the quotient is a two-plane there is exactly one nonminimum
slice. Its strict upper weight bound is supplied by SliceSurplus. -/
theorem unique_exception_on_plane (n : Nat) (hn : Fintype.card W = 2^n)
    (f : W × (Bit × Bit) → Bit) (hf : degree 3 f) (hm : IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0)
    (hs : 4 * weight f < Fintype.card W * Fintype.card (Bit × Bit)) :
    ∃! y : (Bit × Bit), y ≠ 0 ∧
      4 * weight (fun x : W => f (x,y)) ≠ Fintype.card W := by
  classical
  have he' (y : Bit × Bit) : y+y=0 := by revert y; decide
  have hh := (SliceSurplus.at_most_one n hn f hf hz (slice_ne_zero hm hz he') hs).2
  have h : ∃ y : (Bit × Bit), y ≠ 0 ∧
      4 * weight (fun x : W => f (x,y)) ≠ Fintype.card W := by
    by_contra! h
    apply plane_contradicts hf hm hz he (AddMonoidHom.id _) (fun _ _ ha => ha)
    exact h
  obtain ⟨y,hy,hy'⟩ := h
  refine ⟨y,⟨hy,hy'⟩,?_⟩
  intro z hz'
  by_contra hne
  exact (hh z y hz'.1 hy hne).elim hz'.2 hy'

#print axioms plane_avoiding
#print axioms maximal_codimension_le_two
#print axioms unique_exception_on_plane
end Zaremsky.CubicPlane
