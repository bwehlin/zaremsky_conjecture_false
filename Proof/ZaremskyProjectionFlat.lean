import ZaremskyThirtyTwoMaskRank

namespace Zaremsky.ProjectionFlat
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.QuadraticWeight
open Zaremsky.AffineEvaluationRank Zaremsky.OrthogonalCharts Zaremsky.MaskProjection
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

structure Flat (r : A→Bit) where
  H : Type u
  [group : AddCommGroup H]
  [module : Module Bit H]
  [finite : Fintype H]
  b : A
  incl : H→ₗ[Bit] A
  inj : Function.Injective incl
  card : Fintype.card H=16
  contains : ∀ x,r (b+incl x)=1

attribute [instance] Flat.group Flat.module Flat.finite

/-- Eight doubled centers filling their affine span lift to an entire
sixteen-point affine flat of the original mask. -/
theorem from_eight_centers {r : A→Bit} {t : A} (S : Step r t) (hJ : S.j=8) (hV : S.v=4) :
    Nonempty (Flat r) := by
  classical
  let q := OddProjection.double S.patch
  have hQ := S.centers
  change weight q=S.j at hQ
  rw [hJ] at hQ
  have hB := S.center_budget
  change affineRank q+S.v≤S.j at hB
  rw [hJ,hV] at hB
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight q by omega)
  have ha' := (Finset.mem_filter.mp ha).2
  let W := directions q a
  let : Fintype W := Fintype.ofFinite W
  have hD : affineRank q=Module.finrank Bit W+1 := evaluation_rank q a ha'
  have hFin : Module.finrank Bit W≤3 := by omega
  have hC : Fintype.card W=2^Module.finrank Bit W := by
    rw [Module.card_eq_pow_finrank (K:=Bit) (V:=W),ZMod.card]
  have hCap : Fintype.card W≤8 := by
    rw [hC]
    exact Nat.pow_le_pow_right (by decide) hFin
  have hWeight : weight (fun x : W=>q (a+x.val))=8 := by
    have hh := chart_weight q a W.subtype Subtype.val_injective (span_support q a)
    exact hh.symm.trans hQ
  have hFull : ∀ x : W,q (a+x.val)=1 := by
    intro x
    have he : (Finset.univ.filter (fun x : W=>q (a+x.val)=1))=Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ]
      change Fintype.card W≤weight (fun x : W=>q (a+x.val))
      omega
    have H : x∈Finset.univ.filter (fun x : W=>q (a+x.val)=1) := by rw [he]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp H).2
  have hEight : Fintype.card W=8 := by
    have hh := Finset.card_le_univ (Finset.univ.filter (fun x : W=>q (a+x.val)=1))
    change weight (fun x : W=>q (a+x.val))≤Fintype.card W at hh
    omega
  let inc : (W×Bit)→ₗ[Bit] (S.B×Bit) :=
    (W.subtype.comp (LinearMap.fst Bit W Bit)).prod (LinearMap.snd Bit W Bit)
  have hInc : Function.Injective inc := by
    intro x y h
    have h₁ : x.1.val=y.1.val := congrArg (fun z : S.B×Bit=>z.1) h
    have h₂ : x.2=y.2 := congrArg (fun z : S.B×Bit=>z.2) h
    exact Prod.ext (Subtype.ext h₁) h₂
  refine ⟨{
    H := W×Bit
    b := S.base+S.chart (a,0)
    incl := S.chart.comp inc
    inj := S.chart_inj.comp hInc
    card := by rw [Fintype.card_prod,hEight,ZMod.card]
    contains := ?_ }⟩
  rintro ⟨x,b⟩
  have hDbl : S.patch (a+x.val,0)*S.patch (a+x.val,1)=1 := hFull x
  have hbit : ∀ c d : Bit,c*d=1 → c=1 ∧ d=1 := by decide
  have hb : ∀ b : Bit,b=0 ∨ b=1 := by decide
  have hch : S.chart (a,0)+(S.chart.comp inc) (x,b)=S.chart (a+x.val,b) := by
    change S.chart (a,0)+S.chart (x.val,b)=S.chart (a+x.val,b)
    rw [←map_add]
    congr 1
    exact Prod.ext rfl (zero_add b)
  rw [add_assoc,hch,←S.charted]
  rcases hb b with rfl|rfl
  · exact (hbit _ _ hDbl).1
  · exact (hbit _ _ hDbl).2

theorem rank_nine_32_contains_flat (r : A→Bit) (ho : Orthogonal 3 r) (hw : weight r=32)
    (hk : 10≤affineRank r) : Nonempty (Flat r) := by
  obtain ⟨_,s,hj,hv⟩ := ThirtyTwoMaskRank.eight_pair_projection r ho hw hk
  exact from_eight_centers s hj hv

open Zaremsky.ThirtyTwoReduction Zaremsky.AffineBaseline Zaremsky.TwoFlatObstruction
open Zaremsky.MaskChart

/-- If an eighth odd mask contains a sixteen-point affine flat,
that flat's full mass-two spectrum is dominated. -/
theorem dominated (F : Word→Int) (hpos : ∀ a∈labels,0≤walsh F a)
    (h : Flat (mask F 2048)) : Nonempty (FlatWitness F 16) := by
  classical
  let A : IndexedFlat h.H := {
    center := encode h.b
    shift := fun x=>encode (h.incl x)
    shift_zero := by simp only [map_zero]; exact encode_zero
    shift_add := fun x y=>by rw [map_add]; exact encode_add (h.incl x) (h.incl y)
    shift_injective := fun _ _ he=>h.inj (encode_inj he) }
  have hD (a : Word) (ha : a∈labels) : walsh (physical A) a≤walsh F a := by
    let x : Label := ⟨a,ha⟩
    change walsh (physical A) x.val≤walsh F x.val
    rw [raw_indicator A 2048 (by rw [h.card]; decide)]
    by_cases hx : x∈points A
    · rw [ite_eq_left hx]
      obtain ⟨p,_,hp⟩ := Finset.mem_map.mp hx
      change point A p=x at hp
      have he : point A p=encode (h.b+h.incl p) :=
        Subtype.ext (encode_add h.b (h.incl p)).symm
      rw [←hp,he]
      exact MaskChart.cost F 2048 (by decide) hpos _ (h.contains p)
    · rw [ite_eq_right hx]
      exact hpos _ ha
  exact ⟨{H:=h.H,A:=A,card:=by rw [Nat.card_eq_fintype_card,h.card],dominates:=hD}⟩

#print axioms rank_nine_32_contains_flat
#print axioms dominated
end Zaremsky.ProjectionFlat
