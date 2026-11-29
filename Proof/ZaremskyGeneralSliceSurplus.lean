import ZaremskyIntermediateMasks

namespace Zaremsky.GeneralSliceSurplus
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight

variable {W Y : Type*} [Fintype W] [Nonempty W] [Zero Y] [Fintype Y]

/-- Degree-independent slice bookkeeping. A minimum / three-halves gap
on nonempty slices gives at most one exceptional slice below twice minimum. -/
theorem at_most_one (f : W×Y→Bit) (k : Nat) (hz : ∀ x, f (x,0)=0)
    (hG : ∀ y : Y,y≠0 →
      k*weight (fun x : W => f (x,y))=Fintype.card W ∨
      3*Fintype.card W≤2*(k*weight (fun x : W => f (x,y))))
    (hs : k*weight f<Fintype.card W*Fintype.card Y) :
    (∀ y : Y, k*weight (fun x : W => f (x,y))<2*Fintype.card W) ∧
    (∀ y z : Y,y≠0 → z≠0 → y≠z →
      k*weight (fun x : W => f (x,y))=Fintype.card W ∨
      k*weight (fun x : W => f (x,z))=Fintype.card W) := by
  classical
  let m := Fintype.card W
  let g (y : Y) := weight (fun x : W => f (x,y))
  let U := (Finset.univ : Finset Y).erase 0
  let e (y : Y) : Int := (k:Int)*(g y:Int)-(m:Int)
  have hM : 0<m := Fintype.card_pos
  have h0 : g 0=0 := by simp [g,weight,hz,show (0:Bit)≠1 by decide]
  have hgap (y : Y) (hy : y≠0) : k*g y=m ∨ 3*m≤2*(k*g y) := hG y hy
  have hnneg (y : Y) (hy : y ∈ U) : 0 ≤ e y := by
    have hh := hgap y (Finset.mem_erase.mp hy).1
    have H : (k:Int)*(g y:Int)=(m:Int) ∨ 3*(m:Int)≤2*((k:Int)*(g y:Int)) := by
      rcases hh with h|h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    change 0 ≤ (k:Int)*(g y:Int)-(m:Int)
    omega
  have hcard : U.card + 1 = Fintype.card Y := by
    have h : 0 < Fintype.card Y := Fintype.card_pos
    rw [show U.card = Fintype.card Y - 1 by simp [U,Finset.card_erase_of_mem (Finset.mem_univ (0:Y))]]
    omega
  have hsum : (∑ y ∈ U, g y) = weight f := by
    have he := Finset.sum_erase_add (Finset.univ : Finset Y) g (Finset.mem_univ (0:Y))
    rw [h0,add_zero] at he
    exact he.trans (SliceSurplus.weight_sum f).symm
  have hexpand : (∑ y ∈ U, e y) + (m : Int) = (k:Int) * (weight f : Int) - (m : Int)*(Fintype.card Y : Int) + 2*(m : Int) := by
    have hcard' : ((U.card : Nat) : Int) + 1 = (Fintype.card Y : Int) := by exact_mod_cast hcard
    have hsum' : (∑ y ∈ U, (g y : Int)) = (weight f : Int) := by exact_mod_cast hsum
    dsimp only [e]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hsum',Finset.sum_const,nsmul_eq_mul,← hcard']
    ring
  have he : (∑ y ∈ U, e y) < (m : Int) := by
    have hs' : (k:Int) * (weight f : Int) < (m : Int) * (Fintype.card Y : Int) := by exact_mod_cast hs
    omega
  constructor
  · intro y
    by_cases hy : y=0
    · change k*g y<2*m
      simp [hy,h0,hM]
    · have hsub : ({y} : Finset Y) ⊆ U := by simp [U,hy]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnneg x hx)
      simp only [Finset.sum_singleton] at hle
      change (k:Int)*(g y:Int)-(m:Int) ≤ ∑ x ∈ U, e x at hle
      change k*g y<2*m
      have H : (k:Int)*(g y:Int)<2*(m:Int) := by omega
      exact_mod_cast H
  · intro y z hy hz' hyz
    change k*g y=m ∨ k*g z=m
    by_contra! hh
    have hgy := (hgap y hy).resolve_left hh.1
    have hgz := (hgap z hz').resolve_left hh.2
    have H₁ : 3*(m:Int)≤2*((k:Int)*(g y:Int)) := by exact_mod_cast hgy
    have H₂ : 3*(m:Int)≤2*((k:Int)*(g z:Int)) := by exact_mod_cast hgz
    have hsub : ({y,z} : Finset Y) ⊆ U := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [U,hy]
      · obtain rfl := Finset.mem_singleton.mp hx
        simp [U,hz']
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ => hnneg x hx)
    rw [Finset.sum_pair hyz] at hle
    change ((k:Int)*(g y:Int)-(m:Int))+((k:Int)*(g z:Int)-(m:Int)) ≤ ∑ x ∈ U, e x at hle
    omega


#print axioms at_most_one

section geometry
open Zaremsky.CubicSlices Zaremsky.VolumeForms Zaremsky.LeadingForms
variable {W Y : Type*} [AddCommGroup W] [Module Bit W] [Fintype W] [AddCommGroup Y]

def IsProduct (r : Nat) (f : W → Bit) : Prop :=
  ∃ (L : W →+ Cube r) (A : Cube r), Function.Surjective L ∧
    ∀ x, f x=affineProduct A (L x)

omit [Module Bit W] in
theorem common_support {r : Nat} (hr : 2≤r) (f : W×(Bit×Bit)→Bit)
    (hf : degree (r+1) f) (hz : ∀ x, f (x,0)=0)
    (H : ∀ y : Bit×Bit,y≠0 → IsProduct r (fun x : W => f (x,y))) :
    ∃ (ℓ : W→+Bit) (γ : Bit×Bit→Bit), ℓ≠0 ∧
      ∀ y≠0, ∀ x : W, f (x,y)=1 → ℓ x=γ y := by
  classical
  let u : Bit×Bit := (1,0)
  let v : Bit×Bit := (0,1)
  let w : Bit×Bit := (1,1)
  obtain ⟨P,A,hP,hA⟩ := H u (by decide)
  obtain ⟨Q,B,hQ,hB⟩ := H v (by decide)
  obtain ⟨R,C,hR,hC⟩ := H w (by decide)
  change ∀ x, f (x,u)=affineProduct A (P x) at hA
  change ∀ x, f (x,v)=affineProduct B (Q x) at hB
  change ∀ x, f (x,w)=affineProduct C (R x) at hC
  have hL (xs : Fin r → W) : volume P xs+volume Q xs=volume R xs := by
    have he := QuinticSlices.top_add f hf hz u v xs
    rw [show u+v=w by decide,funext hA,funext hB,funext hC] at he
    simpa only [VolumeForms.product_top] using he.symm
  obtain ⟨ℓ,hℓ,h₁,h₂,h₃⟩ := VolumeForms.triple_shared hr P Q R hP hQ hR hL
  have hE (y : Bit×Bit) : ∃ p : Bit, ∀ x : W, f (x,y)=1 → ℓ x=p := by
    have hCases : ∀ y : Bit×Bit, y=0 ∨ y=u ∨ y=v ∨ y=w := by decide
    by_cases hy : y=0
    · exact ⟨0,fun x h => by rw [hy,hz] at h; contradiction⟩
    by_cases hn : ¬ ∃ x : W, f (x,y)=1
    · exact ⟨0,fun x h => (hn ⟨x,h⟩).elim⟩
    obtain ⟨x,hx'⟩ := Classical.byContradiction hn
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

omit [Module Bit W] in
/-- The common functional provides a zero flat twice as large as
the base slice. Its shifts extend affinely over the parameter plane. -/
theorem double_zero_flat {r : Nat} (hr : 2≤r) (f : W × (Bit×Bit) → Bit)
    (hf : degree (r+1) f) (hz : ∀ x : W, f (x,0)=0)
    (he : ∀ x : W, x+x=0)
    (hm : ∀ y : Bit×Bit, y≠0 → IsProduct r (fun x : W => f (x,y))) :
    ∃ (ℓ : W →+ Bit) (b : W × (Bit×Bit))
      (A : (ℓ.ker × (Bit×Bit)) →+ (W × (Bit×Bit))),
      Function.Injective A ∧ (∀ x, f (b+A x)=0) ∧
      Nat.card (ℓ.ker × (Bit×Bit))=2*Nat.card W := by
  classical
  obtain ⟨ℓ,γ,hℓ,h⟩ := common_support hr f hf hz hm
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

omit [Module Bit W] in
theorem plane_contradicts {r : Nat} (hr : 2≤r) {f : W × Y → Bit} (hf : degree (r+1) f) (hm : CubicPlane.IsMaximalZero f)
    (hz : ∀ x : W, f (x,0) = 0) (he : ∀ x : W, x+x=0)
    (P : (Bit × Bit) →+ Y) (hP : Function.Injective P)
    (hw : ∀ j ≠ 0, IsProduct r (fun x : W => f (x,P j))) : False := by
  let A : (W × (Bit × Bit)) →+ (W × Y) :=
    { toFun := fun xi => (xi.1,P xi.2), map_zero' := by simp, map_add' := by simp }
  have ha : Function.Injective A := by
    intro u v h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h1 (hP h2)
  let g : W × (Bit × Bit) → Bit := fun x => f (A x)
  have hg : degree (r+1) g := by simpa only [zero_add] using degree_affine_pull (r+1) hf A 0
  have hgz (x : W) : g (x,0) = 0 := by change f (x,P 0)=0; rw [map_zero]; exact hz x
  obtain ⟨l,b,B,hi,hzero,hcard⟩ := double_zero_flat hr g hg hgz he hw
  have hh := CubicPlane.maximal_bound hm (A.comp B) (ha.comp hi) (A b) (by
    intro x
    change f (A b + A (B x)) = 0
    rw [← map_add]
    exact hzero x)
  rw [hcard] at hh
  have hn : 0 < Nat.card W := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  omega


omit [Module Bit W] in
/-- Once the degree-r minimum/three-halves gap and the minimum mask
shape are available, every below-twice-minimum degree-(r+1) mask
has a maximal zero flat of codimension at most two. -/
theorem maximal_codimension_le_two [Fintype Y] {r k : Nat} (hr : 2≤r)
    (f : W×Y→Bit) (hf : degree (r+1) f) (hm : CubicPlane.IsMaximalZero f)
    (hz : ∀ x : W,f (x,0)=0) (he : ∀ x : W,x+x=0) (hy : ∀ y : Y,y+y=0)
    (hs : k*weight f<Fintype.card W*Fintype.card Y)
    (gap : ∀ g : W→Bit, degree r g → 0<weight g →
      (k*weight g=Fintype.card W ∧ IsProduct r g) ∨
      3*Fintype.card W≤2*(k*weight g)) :
    Fintype.card Y≤4 := by
  classical
  by_contra! hY
  let M (y : Y) : Prop := k*weight (fun x : W => f (x,y))=Fintype.card W
  have hne (y : Y) (hy' : y≠0) : 0<weight (fun x : W => f (x,y)) :=
    CubicPlane.slice_ne_zero hm hz hy y hy'
  have hG (y : Y) : degree r (fun x : W => f (x,y)) := by
    have h := Zaremsky.TopDerivatives.slice_degree_drop r hf (AddMonoidHom.inl W Y) 0
      (fun x => by simpa using hz x) (0,y)
    simpa using h
  have hgap := (at_most_one f k hz (fun y h => (gap _ (hG y) (hne y h)).imp And.left id) hs).2
  have h : ∃ c : Y,∀ y : Y,y≠0 → y≠c → M y := by
    by_cases H : ∃ c : Y,c≠0 ∧ ¬M c
    · obtain ⟨c,hc,ha⟩ := H
      exact ⟨c,fun y hy hne => (hgap y c hy hc hne).resolve_right ha⟩
    · push_neg at H
      exact ⟨0,fun y hy _ => H y hy⟩
  obtain ⟨c,hc⟩ := h
  obtain ⟨P,hP,hPc⟩ := CubicPlane.plane_avoiding hy hY c
  apply plane_contradicts hr hf hm hz he P hP
  intro j hj
  have hne' : P j≠0 := fun h => hj (hP (h.trans (map_zero P).symm))
  have hm' := hc (P j) hne' (hPc j hj)
  have H := gap _ (hG (P j)) (hne _ hne')
  change k*weight (fun x : W => f (x,P j))=Fintype.card W at hm'
  have hn : Fintype.card W>0 := Fintype.card_pos
  exact (H.resolve_right (by rw [hm']; omega)).2

end geometry
#print axioms plane_contradicts
#print axioms maximal_codimension_le_two
end Zaremsky.GeneralSliceSurplus
