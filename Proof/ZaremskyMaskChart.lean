import ZaremskyStrictMaskClassification

namespace Zaremsky.MaskChart
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.TailContainer
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.QuadraticWeight
open Zaremsky.VolumeForms Zaremsky.GeneralPlane Zaremsky.GeneralSliceSurplus

def mask (F : Word→Int) (k : Int) (v : V) : Bit :=
  ((walsh F (encode v).val/k : Int):Bit)

theorem cost (F : Word→Int) (k : Int) (hk : 0<k)
    (hpos : ∀ a∈labels,0≤walsh F a) (v : V) (hv : mask F k v=1) :
    k≤walsh F (encode v).val := by
  have he := (ZMod.intCast_eq_intCast_iff' _ 1 2).mp hv
  have hp := hpos _ (encode v).property
  have hn := Int.ediv_nonneg hp hk.le
  have hd := Int.emod_add_mul_ediv (walsh F (encode v).val) k
  have hm := Int.emod_nonneg (walsh F (encode v).val) (ne_of_gt hk)
  have hb : 1≤walsh F (encode v).val/k := by omega
  have hc := Int.mul_le_mul_of_nonneg_left hb hk.le
  omega

structure Chart (F : Word→Int) (k : Int) (m r : Nat) where
  H : Type
  [group : AddCommGroup H]
  [mod : Module Bit H]
  [finite : Fintype H]
  incl : H→+V
  injective : Function.Injective incl
  b : V
  q : H→Bit
  card : Fintype.card H=2^r*m
  degree : CubicSlices.degree r q
  hweight : m≤weight q ∧ weight q<2*m
  eval : ∀ x,mask F k (b+incl x)=q x
  off : ∀ v, (¬ ∃ x,v=b+incl x) → mask F k v=0

attribute [instance] Chart.group Chart.mod Chart.finite

variable {F : Word→Int} {k : Int} {m r : Nat}

/-- Restricting a supported slice preserves the minimum weight and
lowers degree, while retaining the full ambient-mask identification. -/
theorem restrict (C : Chart F k m (r+1)) (ℓ : C.H→+Bit) (a : Bit)
    (hl : ℓ≠0) (hs : ∀ x,C.q x=1 → ℓ x=a)
    (z : C.H) (hz : ℓ z=a) :
    ∃ D : Chart F k m r,
      ∃ E : D.H ≃+ ℓ.ker, ∀ x, D.q x=C.q (z+(E x).val) := by
  classical
  letI : Fintype ℓ.ker := Fintype.ofFinite _
  letI : Module Bit ℓ.ker := inferInstanceAs (Module Bit (CubicCoordinates.linearize ℓ.ker))
  let p (x : ℓ.ker) := C.q (z+x.val)
  have hcard : Fintype.card ℓ.ker=2^r*m := by
    have h := AffineSection.ker_half ℓ hl
    rw [Nat.card_eq_fintype_card,C.card,pow_succ,Nat.mul_right_comm] at h
    omega
  have hwt : weight p=weight C.q := by
    unfold weight
    apply Finset.card_bij (fun x _ => z+x.val)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact Subtype.ext (add_left_cancel h)
    · intro y hy
      have hh := (Finset.mem_filter.mp hy).2
      let x : ℓ.ker := ⟨y-z,by change ℓ (y-z)=0; rw [map_sub,hs y hh,hz,sub_self]⟩
      have he : z+x.val=y := (add_comm z (y-z)).trans (sub_add_cancel y z)
      exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by change C.q (z+x.val)=1; rwa [he]⟩,he⟩
  obtain ⟨t,ht⟩ := AffineSection.surjective_bit ℓ hl (a+1)
  have hzero (x : ℓ.ker) : C.q (t+x.val)=0 := by
    have hbit : ∀ b : Bit,b=0 ∨ b=1 := by decide
    refine (hbit _).resolve_right (fun h => ?_)
    have H := hs _ h
    rw [map_add,ht,show ℓ x.val=0 from x.property,add_zero] at H
    exact (by decide : ∀ a : Bit,a+1≠a) a H
  have hd : degree r p := by
    have h := TopDerivatives.slice_degree_drop r C.degree ℓ.ker.subtype t hzero (z-t)
    have eq : (fun x : ℓ.ker => C.q (t+x.val+(z-t)))=p := by
      funext x
      change C.q (t+x.val+(z-t))=C.q (z+x.val)
      congr 1
      abel
    change degree r (fun x : ℓ.ker => C.q (t+x.val+(z-t))) at h
    rwa [eq] at h
  let M := C.incl.comp ℓ.ker.subtype
  let b := C.b+C.incl z
  have he (x : ℓ.ker) : b+M x = C.b+C.incl (z+x.val) := by
    change C.b+C.incl z+C.incl x.val=_
    rw [map_add,add_assoc]
  refine ⟨{
    H := ℓ.ker
    incl := M
    injective := C.injective.comp Subtype.val_injective
    b := b
    q := p
    card := hcard
    degree := hd
    hweight := by rw [hwt]; exact C.hweight
    eval := fun x => by rw [he,C.eval]
    off := ?_ },AddEquiv.refl _,fun x => rfl⟩
  intro v hv
  by_cases H : ∃ x,v=C.b+C.incl x
  · obtain ⟨x,hx⟩ := H
    rw [hx,C.eval]
    have hbit : ∀ b : Bit,b=0 ∨ b=1 := by decide
    refine (hbit _).resolve_right (fun hx1 => hv ?_)
    let y : ℓ.ker := ⟨x-z,by change ℓ (x-z)=0; rw [map_sub,hs x hx1,hz,sub_self]⟩
    refine ⟨y,?_⟩
    rw [he]
    have hm : z+y.val=x := (add_comm z (x-z)).trans (sub_add_cancel x z)
    rwa [hm]
  · exact C.off v H

end Zaremsky.MaskChart
