import ZaremskyProjectionSplitting

namespace Zaremsky.MaskProjection
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.CubicOrthogonal
open Zaremsky.ProjectionRanks Zaremsky.QuadraticWeight Zaremsky.AffineEvaluationRank
open Zaremsky.ProjectionSplitting Zaremsky.OrthogonalCharts

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

noncomputable def affineRank (r : A→Bit) : Nat :=
  Module.finrank Bit ↥(LinearMap.range (evaluation r))

def pairEnds (r : A→Bit) (t : A) : Nat :=
  weight (fun x=>r x*r (x+t))

private theorem bit_weight_sum {B : Type*} [Fintype B] (r : B→Bit) :
    weight r=∑ x, if r x=1 then 1 else (0:Nat) := by
  unfold weight
  rw [Finset.card_filter]

omit [Module Bit A] in
private theorem product_pairEnds (r : A×Bit→Bit) :
    pairEnds r (0,1) = 2*weight (OddProjection.double r) := by
  have he (x : A × Bit) : r x*r (x+(0,1))=OddProjection.double r x.1 := by
    rcases x with ⟨x,b⟩
    have hb : ∀ b : Bit,b=0 ∨ b=1 := by decide
    rcases hb b with rfl|rfl
    · change r (x,0)*r (x+0,0+1)=_
      simp [OddProjection.double]
    · change r (x,1)*r (x+0,1+1)=_
      simp [OddProjection.double,show (1:Bit)+1=0 by decide,mul_comm]
  unfold pairEnds
  rw [bit_weight_sum,bit_weight_sum,Finset.mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [he,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  norm_num

omit [Module Bit A] in
private theorem card_ends (r : A→Bit) (t : A) :
    Fintype.card {x // r x*r (x+t)=1}=pairEnds r t := by
  rw [Fintype.card_subtype]
  rfl

omit [Module Bit A] in
/-- A represented difference in an odd-fiber projection lifts to one of
two original directions. Each projected endpoint has a unique lift. -/
theorem pair_lift (r : A×Bit→Bit) (t : A) :
    pairEnds (OddProjection.odd r) t ≤ pairEnds r (t,0)+pairEnds r (t,1) := by
  classical
  let q := OddProjection.odd r
  let f (x : A) : Bit := if r (x,0)=1 then 0 else 1
  have hLive (x : A) (hx : q x=1) : r (x,f x)=1 := by
    have hbit : ∀ a b : Bit,a+b=1 → (a=1 ∨ b=1) := by decide
    rcases hbit _ _ hx with h|h
    · rw [show f x=0 from ite_eq_left h]; exact h
    · by_cases h' : r (x,0)=1
      · simp [f,h']
      · simp [f,h',h]
  let E := {x : A // q x*q (x+t)=1}
  let V (b : Bit) := {x : A×Bit // r x*r (x+(t,b))=1}
  have H (x : E) : r (x.val,f x.val)*r ((x.val,f x.val)+(t,f (x.val+t)-f x.val))=1 := by
    have hb : ∀ a b : Bit,a*b=1 → a=1 ∧ b=1 := by decide
    obtain ⟨h₁,h₂⟩ := hb _ _ x.property
    have hd : (x.val,f x.val)+(t,f (x.val+t)-f x.val) = (x.val+t,f (x.val+t)) := by
      apply Prod.ext
      · rfl
      · change f x.val+(f (x.val+t)-f x.val)=f (x.val+t)
        rw [add_comm,sub_add_cancel]
    rw [hd,hLive _ h₁,hLive _ h₂,one_mul]
  let emb (x : E) : V 0 ⊕ V 1 :=
    if h : f (x.val+t)-f x.val=0 then
      Sum.inl ⟨(x.val,f x.val),by have h' := H x; rwa [h] at h'⟩
    else
      Sum.inr ⟨(x.val,f x.val),by
        have hb : ∀ a : Bit,a≠0 → a=1 := by decide
        have h' := H x
        rwa [hb _ h] at h'⟩
  have hI : Function.Injective emb := by
    intro x y he
    let left : V 0 ⊕ V 1 → A := Sum.elim (fun z=>z.val.1) (fun z=>z.val.1)
    have hleft (z : E) : left (emb z)=z.val := by
      unfold emb
      split <;> rfl
    apply Subtype.ext
    simpa only [hleft] using congrArg left he
  have h := Fintype.card_le_of_injective emb hI
  rw [Fintype.card_sum] at h
  change Fintype.card E≤Fintype.card (V 0)+Fintype.card (V 1) at h
  simpa only [E,V,card_ends] using h

/-- A nonzero paired direction produces an actual smaller cubic
orthogonal mask, with both the size and affine-rank budgets. -/
structure Step (r : A→Bit) (t : A) where
  B : Type u
  [group : AddCommGroup B]
  [module : Module Bit B]
  [finite : Fintype B]
  q : B→Bit
  j : Nat
  v : Nat
  orth : Orthogonal 3 q
  pairs : pairEnds r t=2*j
  positive : 0<j
  size : weight r=weight q+2*j
  rank : affineRank r=1+affineRank q+v
  self : 2*v≤j
  one : 1≤v → 4≤j
  two : 2≤v → 6≤j
  three : 3≤v → v+4≤j
  patch : B×Bit→Bit
  base : A
  chart : (B×Bit) →ₗ[Bit] A
  chart_inj : Function.Injective chart
  charted : ∀ x,patch x=r (base+chart x)
  covers : ∀ x,r x=1 → ∃ y,base+chart y=x
  vertical : chart (0,1)=t
  patched_orth : Orthogonal 3 patch
  projected : q=OddProjection.odd patch
  patch_spans : Function.Injective (evaluation patch)
  normal_dim : v=Module.finrank Bit ↥(LinearMap.ker (evaluation q))
  centers : weight (OddProjection.double patch)=j
  center_budget : affineRank (OddProjection.double patch)+v≤j
  lift : ∀ L : Nat,(∀ t≠(0:A),pairEnds r t≤L) → ∀ z≠(0:B),pairEnds q z≤2*L

attribute [instance] Step.group Step.module Step.finite

theorem along (r : A→Bit) (hr : Orthogonal 3 r) (t a : A) (ht : t≠0)
    (ha : r a=1) (hPair : r (a+t)=1) : Nonempty (Step r t) := by
  classical
  let W := directions r a
  let : Fintype W := Fintype.ofFinite W
  let R : W→Bit := fun x=>r (a+x.val)
  have hR : Orthogonal 3 R :=
    restrict 3 r hr a W.subtype Subtype.val_injective (span_support r a)
  have hw : weight r=weight R :=
    chart_weight r a W.subtype Subtype.val_injective (span_support r a)
  have htW : t∈W := by
    apply Submodule.subset_span
    exact ⟨a+t,hPair,by rw [add_comm,add_sub_cancel_right]⟩
  let d : W := ⟨t,htW⟩
  have hd : d≠0 := fun h=>ht (congrArg Subtype.val h)
  obtain ⟨l,hl⟩ := ShortTrade.sep hd
  let B := LinearMap.ker l
  let : Fintype B := Fintype.ofFinite B
  let e := split l d hl
  let p : B×Bit→Bit := R ∘ e
  have hp : Orthogonal 3 p := by
    have H := restrict 3 R hR 0 e.toLinearMap e.injective (fun x _=>⟨e.symm x,by simp⟩)
    simp only [zero_add] at H
    exact H
  have hSpan : Function.Injective (evaluation p) :=
    split_faithful e R (ProjectionChart.span_faithful r a ha)
  have hRank := ProjectionBudget.bound p hp (ProjectionBudget.faithful_of_spanning p hSpan)
  let q := OddProjection.odd p
  let j := weight (OddProjection.double p)
  let v := Module.finrank Bit ↥(LinearMap.ker (evaluation q))
  have hj : Fintype.card {x // OddProjection.double p x=1}=j := by
    rw [Fintype.card_subtype]
    rfl
  dsimp only at hRank
  change Module.finrank Bit B+1=affineRank q+v ∧ _ at hRank
  rw [hj] at hRank
  have hDim : Module.finrank Bit W = Module.finrank Bit B+1 := by
    have H := e.finrank_eq
    rw [Module.finrank_prod,Module.finrank_self] at H
    exact H.symm
  have hAffine : affineRank r=1+affineRank q+v := by
    have h := evaluation_rank r a ha
    change affineRank r=Module.finrank Bit W+1 at h
    rw [hDim,hRank.1] at h
    omega
  let m := W.subtype.comp e.toLinearMap
  have hi : Function.Injective m := Subtype.val_injective.comp e.injective
  have hCover (x : A) (hx : r x=1) : ∃ y,a+m y=x := by
    obtain ⟨w,hw⟩ := span_support r a x hx
    refine ⟨e.symm w,?_⟩
    change a+W.subtype (e (e.symm w))=x
    rwa [e.apply_symm_apply]
  have hWeight : weight r=weight p := chart_weight r a m hi hCover
  have hPairCount : pairEnds r t=pairEnds p (0,1) := by
    unfold pairEnds
    have hCover' (x : A) (hx : r x*r (x+t)=1) : ∃ y,a+m y=x := by
      have hbit : ∀ b c : Bit,b*c=1 → b=1 := by decide
      exact hCover x (hbit _ _ hx)
    rw [chart_weight _ a m hi hCover']
    congr 1
    funext y
    change r (a+(e y).val)*r ((a+(e y).val)+t)=
      r (a+(e y).val)*r (a+(e (y+(0,1))).val)
    have hh : (e y).val+t=(e (y+(0,1))).val := by
      have H := congrArg Subtype.val (split_one l d hl y)
      have hh : y+(0,1)=(y.1,y.2+1) := by apply Prod.ext <;> simp
      rw [hh]
      exact H
    rw [add_assoc,hh]
  have hLift (w : B×Bit) : pairEnds r (m w)=pairEnds p w := by
    unfold pairEnds
    have hCover' (x : A) (hx : r x*r (x+m w)=1) : ∃ y,a+m y=x := by
      have hbit : ∀ b c : Bit,b*c=1 → b=1 := by decide
      exact hCover x (hbit _ _ hx)
    rw [chart_weight _ a m hi hCover']
    congr 1
    funext y
    change r (a+m y)*r ((a+m y)+m w)=r (a+m y)*r (a+m (y+w))
    rw [map_add,add_assoc]
  have hFinal (L : Nat) (hMax : ∀ t≠(0:A),pairEnds r t≤L) :
      ∀ z≠(0:B),pairEnds q z≤2*L := by
    intro z hz
    have h₀ (b : Bit) : m (z,b)≠0 := fun h=>hz (congrArg Prod.fst (hi (h.trans m.map_zero.symm)))
    have h₁ := hMax _ (h₀ 0)
    have h₂ := hMax _ (h₀ 1)
    rw [hLift] at h₁ h₂
    have H := pair_lift p z
    change pairEnds q z≤_ at H
    omega
  have hPos : 0<j := by
    have h₀ : p (0,0)=1 := by
      change r (a+((0:W)+ (0:Bit) • d).val)=1
      simp [ha]
    have h₁ : p (0,1)=1 := by
      change r (a+((0:W)+(1:Bit) • d).val)=1
      simpa [d] using hPair
    exact Finset.card_pos.mpr ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      change p (0,0)*p (0,1)=1
      rw [h₀,h₁,one_mul]⟩⟩
  exact ⟨{
    B := B
    q := q
    j := j
    v := v
    orth := OddProjection.odd_orthogonal p hp
    pairs := hPairCount.trans (product_pairEnds p)
    positive := hPos
    size := hWeight.trans (OddProjection.size p)
    rank := hAffine
    self := hRank.2.1
    one := hRank.2.2.1
    two := hRank.2.2.2.1
    three := hRank.2.2.2.2
    patch := p
    base := a
    chart := m
    chart_inj := hi
    charted := fun _ => rfl
    covers := hCover
    vertical := by
      change ((0:W)+(1:Bit) • d).val=t
      simp [d]
    patched_orth := hp
    projected := rfl
    patch_spans := hSpan
    normal_dim := rfl
    centers := rfl
    center_budget := by
      have h := ProjectionRanks.rank_bounds p hp (ProjectionBudget.faithful_of_spanning p hSpan)
      have H := h.1
      change v+affineRank (OddProjection.double p)≤Fintype.card {x // OddProjection.double p x=1} at H
      rw [hj] at H
      omega
    lift := hFinal }⟩

#print axioms pair_lift
#print axioms along
end Zaremsky.MaskProjection
