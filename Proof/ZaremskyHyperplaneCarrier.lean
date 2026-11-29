import ZaremskyCubicCaseExclude
import ZaremskyCarrierCorrection

namespace Zaremsky.HyperplaneCarrier
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.TailContainer Zaremsky.CubicSlices Zaremsky.QuadraticWeight

structure Carrier (F : Word → Int) where
  H : Submodule Bit V
  b : V
  q : H → Bit
  hcard : Nat.card H = 8192
  hquad : QuadraticPolar.hasPolar q
  hmask : ∀ x : H, ((walsh F (encode (b+x.val)).val / 16 : Int) : Bit) = q x
  houtside : ∀ v : V, (¬ ∃ x : H, v = b+x.val) →
    ((walsh F (encode v).val / 16 : Int) : Bit) = 0
  hweight : @weight H (Fintype.ofFinite H) q < 4096
  hnzero : ∃ x : H, q x = 1

private theorem exists_nonzero {U : Type*} [AddCommGroup U] [Fintype U]
    (h : Fintype.card U = 2) : ∃ u : U, u≠0 := by
  obtain ⟨x,hx⟩ := CubicPlane.exists_outside ({0} : Finset U) (by simp [h])
  exact ⟨x,by simpa using hx⟩

/-- The nondivisible branch is supported on one affine hyperplane
whose restriction is quadratic and has positive bias. -/
theorem candidate_carrier (F : Word → Int)
    (h0 : F FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, F a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh F a) :
    (∀ a ∈ labels, walsh F a % 32=0) ∨ Nonempty (Carrier F) := by
  classical
  rcases CubicCaseExclude.candidate_hyperplane F h0 hpar hcap hpos with h | h
  · exact Or.inl h
  obtain ⟨g,b,H,J,hHJ,hdeg,hg,hzero,hJ,hlo,hhi⟩ := h
  right
  let : Fintype H := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let E := H.prodEquivOfIsCompl J hHJ
  have hJ' : Fintype.card J = 2 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨j,hj⟩ := exists_nonzero hJ'
  have hcases (y : J) : y=0 ∨ y=j := by
    have hAll : ({0,j} : Finset J) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,hJ',Finset.card_pair (Ne.symm hj)]
    have h := Finset.mem_univ y
    rw [← hAll] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  let b' := b+j.val
  let q (x : H) := g (b'+x.val)
  have hH : Nat.card H = 8192 := by
    have h := Nat.card_congr E.toEquiv
    rw [Nat.card_prod,hJ,AffineFibers.ambient_card] at h
    omega
  have hq : degree 2 q := by
    let M : H →+ V := H.subtype.toAddMonoidHom
    have h := slice_degree_two hdeg M b hzero j.val
    change degree 2 (fun x : H => g ((b+x.val)+j.val)) at h
    have hx (x : H) : (b+x.val)+j.val = b'+x.val := by dsimp only [b']; rw [add_right_comm]
    simpa only [hx] using h
  let q' (x : H × J) := g (b+E x)
  have hW : weight q' = weight g :=
    CubicCoordinates.weight_congr g (E.toEquiv.trans (Equiv.addLeft b))
  have htable (y : J) : weight (fun x : H => q' (x,y)) =
      if y=j then weight q else 0 := by
    rcases hcases y with rfl | hy
    · have H (x : H) : q' (x,0) = 0 := by
        change g (b+E (x,0))=0
        rw [Submodule.coe_prodEquivOfIsCompl']
        simpa using hzero x
      simp [weight,H,Ne.symm hj,show (0:Bit) ≠ 1 by decide]
    · rw [hy,ite_eq_left rfl]
      have HH (x : H) : q' (x,j)=q x := by
        change g (b+E (x,j))=g (b'+x.val)
        rw [Submodule.coe_prodEquivOfIsCompl']
        dsimp only [b']
        rw [add_assoc,add_comm x.val j.val,← add_assoc]
      exact congrArg weight (funext HH)
  have hwq : weight q = weight g := by
    rw [← hW,SliceSurplus.weight_sum]
    simp only [htable,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hq1 : ∃ x : H, q x = 1 := by
    have hq' : 0 < weight q := by rw [hwq]; omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hq'
    exact ⟨x,(Finset.mem_filter.mp hx).2⟩
  refine ⟨⟨H,b',q,hH,polar_of_degree_two hq,fun x => (hg _).symm,?_,?_,hq1⟩⟩
  · intro v hv
    obtain ⟨⟨x,y⟩,he⟩ := E.surjective (v-b)
    have hv' : v = b+(x.val+y.val) := by
      rw [← Submodule.coe_prodEquivOfIsCompl' _ _ hHJ (x,y),he,add_comm,sub_add_cancel]
    rcases hcases y with rfl | hy
    · rw [← hg,hv']
      simpa using hzero x
    
    · exfalso
      rw [hy] at hv'
      apply hv
      refine ⟨x,?_⟩
      rw [hv']
      dsimp only [b']
      rw [add_assoc,add_comm x.val j.val]
  · rwa [hwq]

#print axioms candidate_carrier
end Zaremsky.HyperplaneCarrier
