import ZaremskyFiniteContraction

namespace Zaremsky.Simplicial.FiniteSupport

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T
local instance (priority := low) (T : Type) [Finite T] : Fintype T := Fintype.ofFinite T

variable {V W : Type} {K : Complex V} {L : Complex W}

def chartSet (s : Finset V) : Set (V → ℝ) :=
  {p | (∀ v, 0 ≤ p v) ∧ (∑ v ∈ s, p v) = 1 ∧ ∀ v, v ∉ s → p v = 0}

theorem chartSet_eq_simplex [Finite V] (s : Finset V) : chartSet s = simplex s := by
  ext p
  constructor <;> intro h
  · refine ⟨h.1,?_,h.2.2⟩
    exact (Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => h.2.2 v hv)).symm.trans h.2.1
  · refine ⟨h.1,?_,h.2.2⟩
    exact (Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => h.2.2 v hv)).trans h.2.1

abbrev Chart (s : Finset V) := ↥(chartSet s)

@[ext] structure WeakRealization (K : Complex V) where
  val : V → ℝ
  exists_chart : ∃ s : {s : Finset V // K.face s}, val ∈ chartSet s.val

def chartMap (s : {s : Finset V // K.face s}) (p : Chart s.val) : WeakRealization K :=
  ⟨p.val,⟨s,p.property⟩⟩

/-- The classical weak topology: a set is open iff its trace in every simplex is open. -/
instance : TopologicalSpace (WeakRealization K) :=
  ⨆ s : {s : Finset V // K.face s},
    TopologicalSpace.coinduced (chartMap s) inferInstance

theorem continuous_chartMap (s : {s : Finset V // K.face s}) : Continuous (chartMap s) := by
  apply continuous_iSup_rng (i:=s)
  exact continuous_coinduced_rng

theorem weak_continuous_iff {Y : Type*} [TopologicalSpace Y] (f : WeakRealization K → Y) :
    Continuous f ↔ ∀ s : {s : Finset V // K.face s}, Continuous (f ∘ chartMap s) :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

def pushCoord (s : Finset V) (f : V → W) (p : V → ℝ) (w : W) : ℝ :=
  ∑ v ∈ s, if f v=w then p v else 0

theorem pushCoord_mem (s : Finset V) (f : V → W) (p : Chart s) :
    pushCoord s f p.val ∈ chartSet (s.image f) := by
  refine ⟨fun w => Finset.sum_nonneg (fun v _ => by split; exacts [p.property.1 v,le_rfl]),?_,?_⟩
  · unfold pushCoord
    rw [Finset.sum_comm]
    have he (v : V) (hv : v ∈ s) :
        (∑ w ∈ s.image f, if f v=w then p.val v else 0) = p.val v := by
      simp [Finset.mem_image_of_mem f hv,eq_comm]
    exact (Finset.sum_congr rfl he).trans p.property.2.1
  · intro w hw
    apply Finset.sum_eq_zero
    intro v hv
    exact ite_eq_right (fun e => hw (Finset.mem_image.mpr ⟨v,hv,e⟩))

theorem pushCoord_eq (s t : Finset V) (f : V → W) (p : V → ℝ)
    (hs : p ∈ chartSet s) (ht : p ∈ chartSet t) :
    pushCoord s f p = pushCoord t f p := by
  ext w
  unfold pushCoord
  have h₁ : ∑ v ∈ s, (if f v=w then p v else 0) =
      ∑ v ∈ s ∪ t, (if f v=w then p v else 0) :=
    Finset.sum_subset Finset.subset_union_left (fun v _ hv => by simp [hs.2.2 v hv])
  have h₂ : ∑ v ∈ t, (if f v=w then p v else 0) =
      ∑ v ∈ s ∪ t, (if f v=w then p v else 0) :=
    Finset.sum_subset Finset.subset_union_right (fun v _ hv => by simp [ht.2.2 v hv])
  exact h₁.trans h₂.symm

def affineChart (f : Map K L) (s : {s : Finset V // K.face s}) :
    Chart s.val → Chart (s.val.image f.toFun) :=
  fun p => ⟨pushCoord s.val f.toFun p.val,pushCoord_mem _ _ p⟩

theorem continuous_affineChart (f : Map K L) (s : {s : Finset V // K.face s}) :
    Continuous (affineChart f s) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro w
  apply continuous_finsetSum
  intro v _
  by_cases h : f.toFun v=w
  · simp only [h, ite_true]
    exact (continuous_apply v).comp continuous_subtype_val
  · simpa [h] using (continuous_const : Continuous (fun _ : Chart s.val => (0:ℝ)))

def affineMap (f : Map K L) (p : WeakRealization K) : WeakRealization L :=
  let s := p.exists_chart.choose
  chartMap ⟨s.val.image f.toFun,f.face _ s.property⟩
    (affineChart f s ⟨p.val,p.exists_chart.choose_spec⟩)

theorem affineMap_onChart (f : Map K L) (s : {s : Finset V // K.face s}) (p : Chart s.val) :
    affineMap f (chartMap s p) =
      chartMap ⟨s.val.image f.toFun,f.face _ s.property⟩ (affineChart f s p) := by
  apply WeakRealization.ext
  exact pushCoord_eq _ _ _ _ (chartMap s p).exists_chart.choose_spec p.property

theorem continuous_affineMap (f : Map K L) : Continuous (affineMap f) := by
  rw [weak_continuous_iff]
  intro s
  have h : affineMap f ∘ chartMap s =
      chartMap ⟨s.val.image f.toFun,f.face _ s.property⟩ ∘ affineChart f s :=
    funext (affineMap_onChart f s)
  rw [h]
  exact (continuous_chartMap _).comp (continuous_affineChart f s)

def affine (f : Map K L) : C(WeakRealization K, WeakRealization L) :=
  ⟨affineMap f,continuous_affineMap f⟩

theorem pushCoord_retract (f : V → W) (g : W → V) (h : Function.LeftInverse g f)
    (s : Finset V) (p : Chart s) :
    pushCoord (s.image f) g (pushCoord s f p.val) = p.val := by
  ext u
  unfold pushCoord
  rw [Finset.sum_image h.injective.injOn]
  have he (v : V) (hv : v ∈ s) :
      (if g (f v)=u then ∑ a ∈ s, (if f a=f v then p.val a else 0) else 0) =
        (if v=u then p.val v else 0) := by
    simp only [h v,h.injective.eq_iff]
    simp [hv]
  rw [Finset.sum_congr rfl he]
  by_cases hU : u ∈ s
  · simp [hU]
  · simp [hU,p.property.2.2 u hU]

theorem affine_retract (f : Map K L) (g : Map L K)
    (h : Function.LeftInverse g.toFun f.toFun) :
    Function.LeftInverse (affine g) (affine f) := by
  intro q
  let s := q.exists_chart.choose
  let p : Chart s.val := ⟨q.val,q.exists_chart.choose_spec⟩
  have hp : q = chartMap s p := WeakRealization.ext rfl
  rw [hp]
  change affineMap g (affineMap f (chartMap s p)) = _
  rw [affineMap_onChart,affineMap_onChart]
  apply WeakRealization.ext
  exact pushCoord_retract f.toFun g.toFun h s.val p

#print axioms affine_retract
end
end Zaremsky.Simplicial.FiniteSupport

namespace Zaremsky

/-- The geometric realization with the weak topology on its simplices. -/
abbrev SimplicialComplex.realization {V : Type} (K : SimplicialComplex V) :=
  Simplicial.FiniteSupport.WeakRealization K

end Zaremsky
