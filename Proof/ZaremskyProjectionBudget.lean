import ZaremskyPunctureFour

namespace Zaremsky.ProjectionBudget
open Zaremsky.CubicOrthogonal Zaremsky.AffineBaseline Zaremsky.OddProjection
open Zaremsky.ProjectionRanks

variable {A : Type*} [Fintype A] [AddCommGroup A] [Module Bit A]

/-- The symbolic projection budget used by the short-mask rank table.
The affine-evaluation rank of the odd projection is one more than its
affine span dimension when the odd projection is nonempty. -/
theorem bound (r : A×Bit→Bit) (hr : Orthogonal 3 r)
    (hFaithful : ∀ f : Affine A, (∀ x, odd r x=1 → value f x=0) →
      (∀ x, double r x=1 → value f x=0) → f=0) :
    let k := Module.finrank Bit A+1
    let k' := Module.finrank Bit ↥(LinearMap.range (evaluation (odd r)))
    let v := Module.finrank Bit ↥(LinearMap.ker (evaluation (odd r)))
    let j := Fintype.card {a // double r a=1}
    k=k'+v ∧ 2*v≤j ∧ (1≤v → 4≤j) ∧ (2≤v → 6≤j) ∧ (3≤v → v+4≤j) := by
  let N : Submodule Bit (Affine A) := LinearMap.ker (evaluation (odd r))
  let T := (evaluation (double r)).comp N.subtype
  let Q := LinearMap.range T
  have h := rank_bounds r hr hFaithful
  dsimp only at h ⊢
  have hN : Module.finrank Bit Q=Module.finrank Bit N :=
    LinearMap.finrank_range_of_inj (f:=T) (normal_injective r hFaithful)
  have hMin (f : Q) (hf : f≠0) : 4≤QuadraticWeight.weight f.val := by
    obtain ⟨g,hg⟩ := f.property
    have hnon : T g≠0 := by
      intro he
      exact hf (Subtype.ext (hg.symm.trans he))
    rw [←hg]
    exact normal_minimum r hr g.val
      (fun x hx => congrFun (LinearMap.mem_ker.mp g.property) ⟨x,hx⟩) hnon
  have hLengths := PunctureFour.length_bounds Q hMin (by rw [hN]; exact h.2.1)
  dsimp only at hLengths
  rw [hN] at hLengths
  exact ⟨h.2.2.symm,h.2.1,hLengths⟩

omit [Fintype A] in
/-- Faithfulness in the original chart descends automatically to
the union of doubled and odd centers. -/
theorem faithful_of_spanning (r : A×Bit→Bit)
    (hSpan : Function.Injective (evaluation r)) :
    ∀ f : Affine A, (∀ x, odd r x=1 → value f x=0) →
      (∀ x, double r x=1 → value f x=0) → f=0 := by
  intro f hOdd hDouble
  let F : Affine (A×Bit) := (f.1.comp (LinearMap.fst Bit A Bit),f.2)
  have he : evaluation r F=0 := by
    funext x
    have hx := x.property
    change value f x.val.1=0
    have hcases : ∀ a b : Bit, (a=1 ∨ b=1) → a+b=1 ∨ a*b=1 := by decide
    have hbit : ∀ b : Bit,b=0 ∨ b=1 := by decide
    have hp : r (x.val.1,0)=1 ∨ r (x.val.1,1)=1 := by
      rcases hbit x.val.2 with h|h
      · exact Or.inl (show r (x.val.1,0)=1 from by
          have H : (x.val.1,(0:Bit))=x.val := Prod.ext rfl h.symm
          exact (congrArg r H).trans hx)
      · exact Or.inr (show r (x.val.1,1)=1 from by
          have H : (x.val.1,(1:Bit))=x.val := Prod.ext rfl h.symm
          exact (congrArg r H).trans hx)
    rcases hcases _ _ hp with h|h
    · exact hOdd _ h
    · exact hDouble _ h
  have hF : F=0 := hSpan (he.trans (map_zero (evaluation r)).symm)
  apply Prod.ext
  · ext x
    have h := congrArg (fun F : Affine (A×Bit) => F.1 (x,0)) hF
    exact h
  · exact congrArg (fun g : Affine (A×Bit) => g.2) hF

#print axioms bound
end Zaremsky.ProjectionBudget
