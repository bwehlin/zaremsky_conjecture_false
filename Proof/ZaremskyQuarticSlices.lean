import ZaremskyCubicDivisors
import ZaremskyCubicWeightGap

namespace Zaremsky.QuarticSlices
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.TopDerivatives Zaremsky.CubicLeading Zaremsky.CubicContractions

variable {W Y : Type*} [AddCommGroup W] [Module Bit W] [Fintype W]
  [AddCommGroup Y] [Fintype Y]

/-- Below twice minimum, at most one nonzero quartic slice has
more than the minimum cubic weight. -/
theorem at_most_one (f : W × Y → Bit)
    (hf : degree 4 f) (hz : ∀ x, f (x,0) = 0)
    (hne : ∀ y : Y, y ≠ 0 → 0 < weight (fun x : W => f (x,y)))
    (hs : 8 * weight f < Fintype.card W * Fintype.card Y) :
    (∀ y : Y, 4 * weight (fun x : W => f (x,y)) < Fintype.card W) ∧
    (∀ y z : Y, y ≠ 0 → z ≠ 0 → y ≠ z →
      8 * weight (fun x : W => f (x,y)) = Fintype.card W ∨
      8 * weight (fun x : W => f (x,z)) = Fintype.card W) := by
  classical
  let m := Fintype.card W
  let g (y : Y) := weight (fun x : W => f (x,y))
  let U := (Finset.univ : Finset Y).erase 0
  let e (y : Y) : Int := 8 * (g y : Int) - (m : Int)
  have hM : 0 < m := Fintype.card_pos
  have h0 : g 0 = 0 := by simp [g,weight,hz,show (0:Bit) ≠ 1 by decide]
  have hgap (y : Y) (hy : y ≠ 0) : 8*g y = m ∨ 3*m ≤ 16*g y := by
    refine CubicWeightGap.gap _ ?_ (hne y hy)
    have h := slice_degree_drop 3 hf (AddMonoidHom.inl W Y) 0
      (fun x => by simpa using hz x) (0,y)
    simpa using h
  have hnneg (y : Y) (hy : y ∈ U) : 0 ≤ e y := by
    have hh := hgap y (Finset.mem_erase.mp hy).1
    dsimp [e]
    omega
  have hcard : U.card + 1 = Fintype.card Y := by
    have h : 0 < Fintype.card Y := Fintype.card_pos
    rw [show U.card = Fintype.card Y - 1 by simp [U,Finset.card_erase_of_mem (Finset.mem_univ (0:Y))]]
    omega
  have hsum : (∑ y ∈ U, g y) = weight f := by
    have he := Finset.sum_erase_add (Finset.univ : Finset Y) g (Finset.mem_univ (0:Y))
    rw [h0,add_zero] at he
    exact he.trans (SliceSurplus.weight_sum f).symm
  have hexpand : (∑ y ∈ U, e y) + (m : Int) = 8 * (weight f : Int) - (m : Int)*(Fintype.card Y : Int) + 2*(m : Int) := by
    have hcard' : ((U.card : Nat) : Int) + 1 = (Fintype.card Y : Int) := by exact_mod_cast hcard
    have hsum' : (∑ y ∈ U, (g y : Int)) = (weight f : Int) := by exact_mod_cast hsum
    dsimp only [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum',Finset.sum_const,nsmul_eq_mul,← hcard']
    ring
  have he : (∑ y ∈ U, e y) < (m : Int) := by
    have hs' : 8 * (weight f : Int) < (m : Int) * (Fintype.card Y : Int) := by exact_mod_cast hs
    omega
  constructor
  · intro y
    by_cases hy : y=0
    · change 4 * g y < m
      simp [hy,h0,hM]
    · have hsub : ({y} : Finset Y) ⊆ U := by simp [U,hy]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnneg x hx)
      simp only [Finset.sum_singleton] at hle
      change 8*(g y:Int)-(m:Int) ≤ ∑ x ∈ U, e x at hle
      change 4 * g y < m
      omega
  · intro y z hy hz' hyz
    change 8 * g y = m ∨ 8 * g z = m
    by_contra! hh
    have hgy := (hgap y hy).resolve_left hh.1
    have hgz := (hgap z hz').resolve_left hh.2
    have hsub : ({y,z} : Finset Y) ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [U,hy]
      · obtain rfl := Finset.mem_singleton.mp hx
        simp [U,hz']
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnneg x hx)
    rw [Finset.sum_pair hyz] at hle
    change (8*(g y:Int)-(m:Int))+(8*(g z:Int)-(m:Int)) ≤ ∑ x ∈ U, e x at hle
    omega

omit [Fintype W] [Module Bit W] [Fintype Y] in
theorem top_add (f : W × Y → Bit) (hf : degree 4 f)
    (hz : ∀ x, f (x,0)=0) (a b : Y) (x y z : W) :
    leading (fun w => f (w,a+b)) x y z =
      leading (fun w => f (w,a)) x y z + leading (fun w => f (w,b)) x y z := by
  have he : degree ([x,y,z].length+1) f := hf
  obtain ⟨L,hL⟩ := slice_top_additive [x,y,z] he (AddMonoidHom.inl W Y) 0
    (fun w => by change f (0+(w,0))=0; rw [zero_add]; exact hz w) 0
  have h (t : Y) : L (0,t) = leading (fun w => f (w,t)) x y z := by
    have hh := hL (0,t)
    change L (0,t) = iter [x,y,z] (fun w => f (0+(w,0)+(0,t))) 0 at hh
    simpa only [zero_add,Prod.mk_add_mk,add_zero,leading] using hh
  rw [← h,← h,← h]
  simpa only [Prod.mk_add_mk,zero_add] using L.map_add (0,a) (0,b)

omit [Module Bit W] [Fintype W] in
private theorem constant_on_product (g : W → Bit) (a b c ℓ : W →+ Bit) (A B C : Bit)
    (he : ∀ x, g x=(A+a x)*(B+b x)*(C+c x))
    (hk : ∀ x∈(coords a b c).ker, ℓ x=0) (x z : W) (hx : g x=1) (hz : g z=1) :
    ℓ x=ℓ z := by
  have bit (a b c : Bit) : a*b*c=1 → a=1 ∧ b=1 ∧ c=1 := by revert a b c; decide
  rw [he] at hx hz
  have u := bit _ _ _ hx
  have v := bit _ _ _ hz
  have h : x-z ∈ (coords a b c).ker := by
    have ha : a x=a z := add_left_cancel (u.1.trans v.1.symm)
    have hb : b x=b z := add_left_cancel (u.2.1.trans v.2.1.symm)
    have hc : c x=c z := add_left_cancel (u.2.2.trans v.2.2.symm)
    change (a (x-z),b (x-z),c (x-z))=(0,0,0)
    rw [map_sub,map_sub,map_sub,ha,hb,hc,sub_self,sub_self,sub_self]
  have hh := hk _ h
  rwa [map_sub,sub_eq_zero] at hh

/-- Three minimum cubic slices on a two-plane have a common
nonzero functional on their supports, with possibly different shifts. -/
theorem common_support (f : W × (Bit×Bit) → Bit)
    (hf : degree 4 f) (hz : ∀ x : W, f (x,0)=0)
    (hm : ∀ y : Bit×Bit, y≠0 → 8*weight (fun x : W => f (x,y))=Fintype.card W) :
    ∃ (ℓ : W →+ Bit) (γ : Bit×Bit → Bit), ℓ≠0 ∧
      ∀ y ≠ 0, ∀ x : W, f (x,y)=1 → ℓ x=γ y := by
  classical
  have hp (y : Bit×Bit) (hy : y≠0) : 0<weight (fun x : W => f (x,y)) := by
    have h := hm y hy
    have H : 0<Fintype.card W := Fintype.card_pos
    omega
  have H (y : Bit×Bit) (hy : y≠0) : CubicWeightGap.Product (fun x : W => f (x,y)) := by
    have h := slice_degree_drop 3 hf (AddMonoidHom.inl W (Bit×Bit)) 0
      (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hz x) (0,y)
    change degree 3 (fun x : W => f (0+(x,0)+(0,y))) at h
    have hd : degree 3 (fun x : W => f (x,y)) := by
      simpa only [zero_add,Prod.mk_add_mk,add_zero] using h
    have hG := CubicWeightGap.gap_form _ hd (hp y hy)
    have h := hm y hy
    have hN : 0<Fintype.card W := Fintype.card_pos
    exact (hG.resolve_right (by omega)).2
  let u : Bit×Bit := (1,0)
  let v : Bit×Bit := (0,1)
  let w : Bit×Bit := (1,1)
  obtain ⟨a,b,c,A,B,C,hA,hA'⟩ := H u (by decide)
  obtain ⟨d,e,f₁,D,E,F,hB,hB'⟩ := H v (by decide)
  obtain ⟨i,j,k,I,J,K,hC,hC'⟩ := H w (by decide)
  have hL (x y z : W) : volume a b c x y z+volume d e f₁ x y z=volume i j k x y z := by
    have he := top_add f hf hz u v x y z
    rw [show u+v=w by decide,funext hA',funext hB',funext hC'] at he
    simpa only [leading_product] using he.symm
  obtain ⟨ℓ,hℓ,h₁,h₂,h₃⟩ := CubicDivisors.triple_shared a b c d e f₁ i j k hA hB hC hL
  have hE (y : Bit×Bit) : ∃ p : Bit, ∀ x : W, f (x,y)=1 → ℓ x=p := by
    have hCases : ∀ y : Bit×Bit, y=0 ∨ y=u ∨ y=v ∨ y=w := by decide
    by_cases hy : y=0
    · exact ⟨0,fun x h => by rw [hy,hz] at h; contradiction⟩
    have hp' := hp y hy
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp'
    have hx' := (Finset.mem_filter.mp hx).2
    refine ⟨ℓ x,fun z hz' => ?_⟩
    rcases (hCases y).resolve_left hy with h|h|h
    · rw [h] at hx' hz'
      exact constant_on_product _ a b c ℓ A B C hA' h₁ z x hz' hx'
    · rw [h] at hx' hz'
      exact constant_on_product _ d e f₁ ℓ D E F hB' h₂ z x hz' hx'
    · rw [h] at hx' hz'
      exact constant_on_product _ i j k ℓ I J K hC' h₃ z x hz' hx'
  choose γ hγ using hE
  exact ⟨ℓ,γ,hℓ,fun y _ => hγ y⟩

/-- The common functional provides a zero flat twice as large as
the base slice. Its shifts extend affinely over the parameter plane. -/
theorem double_zero_flat (f : W × (Bit×Bit) → Bit)
    (hf : degree 4 f) (hz : ∀ x : W, f (x,0)=0)
    (he : ∀ x : W, x+x=0)
    (hm : ∀ y : Bit×Bit, y≠0 → 8*weight (fun x : W => f (x,y))=Fintype.card W) :
    ∃ (ℓ : W →+ Bit) (b : W × (Bit×Bit))
      (A : (ℓ.ker × (Bit×Bit)) →+ (W × (Bit×Bit))),
      Function.Injective A ∧ (∀ x, f (b+A x)=0) ∧
      Nat.card (ℓ.ker × (Bit×Bit))=2*Nat.card W := by
  classical
  obtain ⟨ℓ,γ,hℓ,h⟩ := common_support f hf hz hm
  obtain ⟨a,ha⟩ : ∃ a, ℓ a=1 := by
    by_contra! hh
    apply hℓ
    apply AddMonoidHom.ext
    intro x
    have hBit (b : Bit) : b=0 ∨ b=1 := by revert b; decide
    exact (hBit _).resolve_right (hh x)
  obtain ⟨b,A,hi,hz'⟩ := SliceEnlarge.enlarge f hz ℓ a ha (he a) γ h
  refine ⟨ℓ,b,A,hi,hz',?_⟩
  have hsur : Function.Surjective ℓ := by
    intro v
    have hb (v : Bit) : v = 0 ∨ v = 1 := by revert v; decide
    rcases hb v with rfl | rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨a,ha⟩
  have hi : ℓ.ker.index = 2 := by
    rw [AddSubgroup.index_ker ℓ,AddMonoidHom.range_eq_top.mpr hsur,
      AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]
  have hk := ℓ.ker.card_mul_index
  rw [hi] at hk
  have hbits : Nat.card (Bit × Bit) = 4 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]
  rw [Nat.card_prod,hbits,← hk]
  omega

omit [Fintype Y] in
theorem plane_contradicts {f : W × Y → Bit} (hf : degree 4 f) (hm : CubicPlane.IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0)
    (P : (Bit × Bit) →+ Y) (hP : Function.Injective P)
    (hw : ∀ j ≠ 0, 8 * weight (fun x : W => f (x,P j)) = Fintype.card W) : False := by
  let A : (W × (Bit × Bit)) →+ (W × Y) :=
    { toFun := fun xi => (xi.1,P xi.2), map_zero' := by simp, map_add' := by simp }
  have ha : Function.Injective A := by
    intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (hP h2)
  let g : W × (Bit × Bit) → Bit := fun x => f (A x)
  have hg : degree 4 g := by simpa only [zero_add] using degree_affine_pull 4 hf A 0
  have hgz (x : W) : g (x,0) = 0 := by change f (x,P 0)=0; rw [map_zero]; exact hz x
  obtain ⟨l,b,B,hi,hzero,hcard⟩ := double_zero_flat g hg hgz he hw
  have hh := CubicPlane.maximal_bound hm (A.comp B) (ha.comp hi) (A b) (by
    intro x
    change f (A b + A (B x)) = 0
    rw [← map_add]
    exact hzero x)
  rw [hcard] at hh
  have hn : 0 < Nat.card W := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  omega

/-- At weight below one eighth, a maximal zero slice of a quartic has
at most four parallel translates: its codimension is at most two. -/
theorem maximal_codimension_le_two
    (f : W × Y → Bit) (hf : degree 4 f) (hm : CubicPlane.IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0) (he' : ∀ y : Y, y+y=0)
    (hs : 8 * weight f < Fintype.card W * Fintype.card Y) : Fintype.card Y ≤ 4 := by
  classical
  by_contra! hy
  let M (y : Y) : Prop := 8 * weight (fun x : W => f (x,y)) = Fintype.card W
  have hgap := (at_most_one f hf hz (CubicPlane.slice_ne_zero hm hz he') hs).2
  have h : ∃ c : Y, ∀ y : Y, y ≠ 0 → y ≠ c → M y := by
    by_cases H : ∃ c : Y, c ≠ 0 ∧ ¬ M c
    · obtain ⟨c,hc,ha⟩ := H
      exact ⟨c,fun y hy hne => (hgap y c hy hc hne).resolve_right ha⟩
    · push_neg at H
      exact ⟨0,fun y hy _ => H y hy⟩
  obtain ⟨c,hc⟩ := h
  obtain ⟨P,hP,hPc⟩ := CubicPlane.plane_avoiding he' hy c
  exact plane_contradicts hf hm hz he P hP (fun j hj => hc (P j)
    (fun H => hj (hP (H.trans (map_zero P).symm))) (hPc j hj))

/-- When the quotient is a two-plane there is exactly one nonminimum
slice. Its strict upper weight bound is supplied by SliceSurplus. -/
theorem unique_exception_on_plane
    (f : W × (Bit × Bit) → Bit) (hf : degree 4 f) (hm : CubicPlane.IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0)
    (hs : 8 * weight f < Fintype.card W * Fintype.card (Bit × Bit)) :
    ∃! y : (Bit × Bit), y ≠ 0 ∧
      8 * weight (fun x : W => f (x,y)) ≠ Fintype.card W := by
  classical
  have he' (y : Bit × Bit) : y+y=0 := by revert y; decide
  have hh := (at_most_one f hf hz (CubicPlane.slice_ne_zero hm hz he') hs).2
  have h : ∃ y : (Bit × Bit), y ≠ 0 ∧
      8 * weight (fun x : W => f (x,y)) ≠ Fintype.card W := by
    by_contra! h
    apply plane_contradicts hf hm hz he (AddMonoidHom.id _) (fun _ _ ha => ha)
    exact h
  obtain ⟨y,hy,hy'⟩ := h
  refine ⟨y,⟨hy,hy'⟩,?_⟩
  intro z hz'
  by_contra hne
  exact (hh z y hz'.1 hy hne).elim hz'.2 hy'

#print axioms at_most_one
#print axioms common_support
#print axioms double_zero_flat
#print axioms maximal_codimension_le_two
#print axioms unique_exception_on_plane
end Zaremsky.QuarticSlices
