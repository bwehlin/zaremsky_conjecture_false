import ZaremskyVolumeForms

namespace Zaremsky.ShortTrade
open scoped BigOperators
open Zaremsky.AffineBaseline 

variable {T : Type*} [AddCommGroup T] [Module Bit T]

abbrev Dual (T : Type*) [AddCommGroup T] [Module Bit T] := T →ₗ[Bit] Bit

def AffineOrth (S : Finset T) : Prop :=
  ∀ (a : Dual T) (c : Bit), (∑ x ∈ S, (c+a x))=0

def QuadraticOrth (S : Finset T) : Prop :=
  ∀ (a b : Dual T) (c d : Bit), (∑ x ∈ S, (c+a x)*(d+b x))=0

theorem affine_of_quadratic (S : Finset T) (h : QuadraticOrth S) : AffineOrth S := by
  intro a c
  simpa using h a 0 c 1

theorem affine_even (S : Finset T) (h : AffineOrth S) : S.card % 2=0 := by
  have h0 := h 0 1
  simp only [LinearMap.zero_apply,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one] at h0
  exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mp h0

theorem sep {x : T} (hx : x≠0) : ∃ a : Dual T, a x = 1 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let b := Module.Free.chooseBasis Bit T
  have h : b.repr x≠0 := by
    intro h
    apply hx
    apply b.repr.injective
    rwa [map_zero]
  have h' : ∃ i, b.repr x i ≠ 0 := by
    by_contra! H
    apply h
    ext i
    exact H i
  obtain ⟨i,hi⟩ := h'
  let a := (Finsupp.lapply i).comp b.repr.toLinearMap
  refine ⟨a,?_⟩
  have he (r : Bit) : r=0 ∨ r=1 := by revert r; decide
  exact (he _).resolve_left hi

theorem separate {x y : T} (h : x≠y) : ∃ a : Dual T, a x≠a y := by
  obtain ⟨a,ha⟩ := sep (sub_ne_zero.mpr h)
  refine ⟨a,?_⟩
  rw [map_sub] at ha
  intro he
  rw [he,sub_self] at ha
  exact zero_ne_one ha

theorem affine_minimum (S : Finset T) (h : AffineOrth S) (hn : S.Nonempty) : 4≤S.card := by
  classical
  have he := affine_even S h
  have hp := Finset.card_pos.mpr hn
  by_contra! H
  have h2 : S.card=2 := by omega
  obtain ⟨x,y,hxy,hy⟩ := Finset.card_eq_two.mp h2
  obtain ⟨a,ha⟩ := separate hxy
  have hh := h a 0
  rw [hy,Finset.sum_insert (by simpa using hxy),Finset.sum_singleton,zero_add,zero_add] at hh
  have hzero (a b : Bit) : a+b=0 → a=b := by revert a b; decide
  exact ha (hzero _ _ hh)

theorem split_orthogonal (S : Finset T) (h : QuadraticOrth S) (a : Dual T) (ε : Bit) :
    AffineOrth (S.filter (fun x => a x=ε)) := by
  classical
  intro b c
  have H := h a b (1-ε) c
  have he (z t ε : Bit) : (1-ε+z)*t = if z=ε then t else 0 := by revert z t ε; decide
  simp only [he,← Finset.sum_filter] at H
  exact H

/-- A nonempty binary set orthogonal to all quadratic affine tests
must have at least eight distinct points. -/
theorem quadratic_minimum (S : Finset T) (hs : QuadraticOrth S) (hn : S.Nonempty) : 8≤S.card := by
  classical
  obtain ⟨x,hx⟩ := hn
  have hcard := affine_minimum S (affine_of_quadratic S hs) ⟨x,hx⟩
  obtain ⟨y,hy,hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({x} : Finset T).card < S.card by simp; omega)
  have hxy : x≠y := fun he => hy' (Finset.mem_singleton.mpr he.symm)
  obtain ⟨a,ha⟩ := separate hxy
  have H₁ := affine_minimum _ (split_orthogonal S hs a (a x))
    ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩
  have H₂ := affine_minimum _ (split_orthogonal S hs a (a y))
    ⟨y,Finset.mem_filter.mpr ⟨hy,rfl⟩⟩
  have hd : Disjoint (S.filter (fun z => a z=a x)) (S.filter (fun z => a z=a y)) :=
    Finset.disjoint_left.mpr (fun z hz hw => ha
      (((Finset.mem_filter.mp hz).2).symm.trans (Finset.mem_filter.mp hw).2))
  have hU : S.filter (fun z => a z=a x) ∪ S.filter (fun z => a z=a y) ⊆ S :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have H := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hd] at H
  omega

variable [Fintype T]

/-- Signed first and second affine test moments pass to quadratic
orthogonality of odd-multiplicity rows without any division in F₂. -/
theorem odd_support_orthogonal (D : T → Int)
    (h : ∀ (a b : Dual T) (c d : Bit),
      (∑ x, D x * ((c+a x).val : Int)*((d+b x).val : Int))=0) :
    QuadraticOrth (Finset.univ.filter (fun x => D x%2=1)) := by
  classical
  intro a b c d
  have he (x : T) :
      ((D x * ((c+a x).val : Int)*((d+b x).val : Int) : Int) : Bit) =
      if D x%2=1 then (c+a x)*(d+b x) else 0 := by
    push_cast
    have hval (r : Bit) : ((r.val : Nat) : Bit)=r := ZMod.natCast_zmod_val r
    rw [hval,hval]
    by_cases hz : D x%2=1
    · have h1 : (D x:Bit)=1 := (ZMod.intCast_eq_intCast_iff' _ 1 2).mpr hz
      rw [ite_eq_left hz,h1,one_mul]
    · have h0 : D x%2=0 := by omega
      have h1 : (D x:Bit)=0 := (ZMod.intCast_eq_intCast_iff' _ 0 2).mpr h0
      rw [ite_eq_right hz,h1,zero_mul,zero_mul]
  have H := congrArg (fun z : Int => (z:Bit)) (h a b c d)
  rw [Int.cast_sum] at H
  simp only [he,← Finset.sum_filter,Int.cast_zero] at H
  exact H

#print axioms quadratic_minimum
#print axioms odd_support_orthogonal
end Zaremsky.ShortTrade
