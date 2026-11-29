import ZaremskyVolumeForms
import ZaremskyQuinticMask

namespace Zaremsky.QuinticSlices
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.TopDerivatives Zaremsky.VolumeForms Zaremsky.LeadingForms
variable {W Y : Type*} [AddCommGroup W] [Module Bit W] [Fintype W]
  [AddCommGroup Y] [Fintype Y]

/-- Below twice minimum, at most one nonzero quintic slice has
more than the minimum quartic weight. -/
theorem at_most_one (f : W × Y → Bit)
    (hf : degree 5 f) (hz : ∀ x, f (x,0) = 0)
    (hne : ∀ y : Y, y ≠ 0 → 0 < weight (fun x : W => f (x,y)))
    (hs : 16 * weight f < Fintype.card W * Fintype.card Y) :
    (∀ y : Y, 8 * weight (fun x : W => f (x,y)) < Fintype.card W) ∧
    (∀ y z : Y, y ≠ 0 → z ≠ 0 → y ≠ z →
      16 * weight (fun x : W => f (x,y)) = Fintype.card W ∨
      16 * weight (fun x : W => f (x,z)) = Fintype.card W) := by
  classical
  let m := Fintype.card W
  let g (y : Y) := weight (fun x : W => f (x,y))
  let U := (Finset.univ : Finset Y).erase 0
  let e (y : Y) : Int := 16 * (g y : Int) - (m : Int)
  have hM : 0 < m := Fintype.card_pos
  have h0 : g 0 = 0 := by simp [g,weight,hz,show (0:Bit) ≠ 1 by decide]
  have hgap (y : Y) (hy : y ≠ 0) : 16*g y = m ∨ 3*m ≤ 32*g y := by
    refine (QuarticWeightGap.gap_form _ ?_ (hne y hy)).imp And.left id
    have h := slice_degree_drop 4 hf (AddMonoidHom.inl W Y) 0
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
  have hexpand : (∑ y ∈ U, e y) + (m : Int) = 16 * (weight f : Int) - (m : Int)*(Fintype.card Y : Int) + 2*(m : Int) := by
    have hcard' : ((U.card : Nat) : Int) + 1 = (Fintype.card Y : Int) := by exact_mod_cast hcard
    have hsum' : (∑ y ∈ U, (g y : Int)) = (weight f : Int) := by exact_mod_cast hsum
    dsimp only [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum',Finset.sum_const,nsmul_eq_mul,← hcard']
    ring
  have he : (∑ y ∈ U, e y) < (m : Int) := by
    have hs' : 16 * (weight f : Int) < (m : Int) * (Fintype.card Y : Int) := by exact_mod_cast hs
    omega
  constructor
  · intro y
    by_cases hy : y=0
    · change 8 * g y < m
      simp [hy,h0,hM]
    · have hsub : ({y} : Finset Y) ⊆ U := by simp [U,hy]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnneg x hx)
      simp only [Finset.sum_singleton] at hle
      change 16*(g y:Int)-(m:Int) ≤ ∑ x ∈ U, e x at hle
      change 8 * g y < m
      omega
  · intro y z hy hz' hyz
    change 16 * g y = m ∨ 16 * g z = m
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
    change (16*(g y:Int)-(m:Int))+(16*(g z:Int)-(m:Int)) ≤ ∑ x ∈ U, e x at hle
    omega


omit [Fintype W] [Module Bit W] [Fintype Y] in
theorem top_add {r : Nat} (f : W×Y → Bit) (hf : degree (r+1) f)
    (hz : ∀ x, f (x,0)=0) (a b : Y) (v : Fin r → W) :
    iter (List.ofFn v) (fun w => f (w,a+b)) 0 =
      iter (List.ofFn v) (fun w => f (w,a)) 0 +
      iter (List.ofFn v) (fun w => f (w,b)) 0 := by
  have he : degree ((List.ofFn v).length+1) f := by simpa using hf
  obtain ⟨L,hL⟩ := slice_top_additive (List.ofFn v) he (AddMonoidHom.inl W Y) 0
    (fun w => by change f (0+(w,0))=0; rw [zero_add]; exact hz w) 0
  have h (t : Y) : L (0,t) = iter (List.ofFn v) (fun x => f (x,t)) 0 := by
    have hh := hL (0,t)
    change L (0,t) = iter (List.ofFn v) (fun w => f (0+(w,0)+(0,t))) 0 at hh
    simpa only [zero_add,Prod.mk_add_mk,add_zero] using hh
  rw [← h,← h,← h]
  simpa only [Prod.mk_add_mk,zero_add] using L.map_add (0,a) (0,b)

private theorem normalize {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]
    (g : T → Bit) (h : QuarticWeightGap.Product g) :
    ∃ (L : T →+ Cube 4) (A : Cube 4), Function.Surjective L ∧
      ∀ x, g x = affineProduct A (L x) := by
  obtain ⟨a,b,c,d,A,B,C,D,hs,h⟩ := h
  let L : T →+ Cube 4 :=
    { toFun := fun x => ![a x,b x,c x,d x]
      map_zero' := by ext i; fin_cases i <;> simp
      map_add' := by intro x y; ext i; fin_cases i <;> simp }
  refine ⟨L,![A,B,C,D],?_,?_⟩
  · intro v
    obtain ⟨x,hx⟩ := hs (v 0,v 1,v 2,v 3)
    refine ⟨x,funext (fun i => ?_)⟩
    have h₀ := congrArg Prod.fst hx
    have h₁ := congrArg (fun p : Bit×CubicContractions.Trip => p.2.1) hx
    have h₂ := congrArg (fun p : Bit×CubicContractions.Trip => p.2.2.1) hx
    have h₃ := congrArg (fun p : Bit×CubicContractions.Trip => p.2.2.2) hx
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · intro x
    rw [h,affineProduct]
    simp [L,Fin.prod_univ_succ,mul_assoc]

/-- Three minimum quartic slices on a plane share a nonzero selector. -/
theorem common_support (f : W×(Bit×Bit) → Bit) (hf : degree 5 f) (hz : ∀ x, f (x,0)=0)
    (hm : ∀ y : Bit×Bit, y≠0 → 16*weight (fun x : W => f (x,y))=Fintype.card W) :
    ∃ (ℓ : W →+ Bit) (γ : Bit×Bit → Bit), ℓ≠0 ∧
      ∀ y ≠ 0, ∀ x : W, f (x,y)=1 → ℓ x=γ y := by
  classical
  have hp (y : Bit×Bit) (hy : y≠0) : 0<weight (fun x : W => f (x,y)) := by
    have h := hm y hy
    have H : 0<Fintype.card W := Fintype.card_pos
    omega
  have H (y : Bit×Bit) (hy : y≠0) : ∃ (L : W →+ Cube 4) (A : Cube 4),
      Function.Surjective L ∧ ∀ x, f (x,y)=affineProduct A (L x) := by
    have h := slice_degree_drop 4 hf (AddMonoidHom.inl W (Bit×Bit)) 0
      (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hz x) (0,y)
    change degree 4 (fun x : W => f (0+(x,0)+(0,y))) at h
    have hd : degree 4 (fun x : W => f (x,y)) := by
      simpa only [zero_add,Prod.mk_add_mk,add_zero] using h
    have hG := QuarticWeightGap.gap_form _ hd (hp y hy)
    have h := hm y hy
    have hN : 0<Fintype.card W := Fintype.card_pos
    exact normalize _ (hG.resolve_right (by omega)).2
  let u : Bit×Bit := (1,0)
  let v : Bit×Bit := (0,1)
  let w : Bit×Bit := (1,1)
  obtain ⟨P,A,hP,hA⟩ := H u (by decide)
  obtain ⟨Q,B,hQ,hB⟩ := H v (by decide)
  obtain ⟨R,C,hR,hC⟩ := H w (by decide)
  have hL (xs : Fin 4 → W) : volume P xs+volume Q xs=volume R xs := by
    have he := top_add f hf hz u v xs
    rw [show u+v=w by decide,funext hA,funext hB,funext hC] at he
    simpa only [VolumeForms.product_top] using he.symm
  obtain ⟨ℓ,hℓ,h₁,h₂,h₃⟩ := VolumeForms.triple_shared (by decide) P Q R hP hQ hR hL
  have hE (y : Bit×Bit) : ∃ p : Bit, ∀ x : W, f (x,y)=1 → ℓ x=p := by
    have hCases : ∀ y : Bit×Bit, y=0 ∨ y=u ∨ y=v ∨ y=w := by decide
    by_cases hy : y=0
    · exact ⟨0,fun x h => by rw [hy,hz] at h; contradiction⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (hp y hy)
    have hx' := (Finset.mem_filter.mp hx).2
    change f (x,y)=1 at hx'
    refine ⟨ℓ x,fun z hz' => ?_⟩
    rcases (hCases y).resolve_left hy with h|h|h
    · rw [h,hA] at hx' hz'
      exact product_const_on P A ℓ h₁ z x hz' hx'
    · rw [h,hB] at hx' hz'
      exact product_const_on Q B ℓ h₂ z x hz' hx'
    · rw [h,hC] at hx' hz'
      exact product_const_on R C ℓ h₃ z x hz' hx'
  choose γ hγ using hE
  exact ⟨ℓ,γ,hℓ,fun y _ => hγ y⟩

/-- The common functional provides a zero flat twice as large as
the base slice. Its shifts extend affinely over the parameter plane. -/
theorem double_zero_flat (f : W × (Bit×Bit) → Bit)
    (hf : degree 5 f) (hz : ∀ x : W, f (x,0)=0)
    (he : ∀ x : W, x+x=0)
    (hm : ∀ y : Bit×Bit, y≠0 → 16*weight (fun x : W => f (x,y))=Fintype.card W) :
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
theorem plane_contradicts {f : W × Y → Bit} (hf : degree 5 f) (hm : CubicPlane.IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0)
    (P : (Bit × Bit) →+ Y) (hP : Function.Injective P)
    (hw : ∀ j ≠ 0, 16 * weight (fun x : W => f (x,P j)) = Fintype.card W) : False := by
  let A : (W × (Bit × Bit)) →+ (W × Y) :=
    { toFun := fun xi => (xi.1,P xi.2), map_zero' := by simp, map_add' := by simp }
  have ha : Function.Injective A := by
    intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (hP h2)
  let g : W × (Bit × Bit) → Bit := fun x => f (A x)
  have hg : degree 5 g := by simpa only [zero_add] using degree_affine_pull 5 hf A 0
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
    (f : W × Y → Bit) (hf : degree 5 f) (hm : CubicPlane.IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0) (he' : ∀ y : Y, y+y=0)
    (hs : 16 * weight f < Fintype.card W * Fintype.card Y) : Fintype.card Y ≤ 4 := by
  classical
  by_contra! hy
  let M (y : Y) : Prop := 16 * weight (fun x : W => f (x,y)) = Fintype.card W
  have hgap := (at_most_one f hf hz (CubicPlane.slice_ne_zero hm hz he') hs).2
  have h : ∃ c : Y, ∀ y : Y, y ≠ 0 → y ≠ c → M y := by
    by_cases H : ∃ c : Y, c ≠ 0 ∧ ¬ M c
    · obtain ⟨c,hc,ha⟩ := H
      exact ⟨c,fun y hy hne => (hgap y c hy hc hne).resolve_right ha⟩
    · push Not at H
      exact ⟨0,fun y hy _ => H y hy⟩
  obtain ⟨c,hc⟩ := h
  obtain ⟨P,hP,hPc⟩ := CubicPlane.plane_avoiding he' hy c
  exact plane_contradicts hf hm hz he P hP (fun j hj => hc (P j)
    (fun H => hj (hP (H.trans (map_zero P).symm))) (hPc j hj))


#print axioms maximal_codimension_le_two
end Zaremsky.QuinticSlices
