import ZaremskyQuarticCarrier

namespace Zaremsky.QuarticChart
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight Zaremsky.TopDerivatives Zaremsky.CubicNormalForm

structure Chart (F : Word → Int) where
  H : Type
  [groupH : AddCommGroup H]
  [moduleH : Module Bit H]
  [finiteH : Fintype H]
  E : H×Bit ≃+ V
  b : V
  q : H → Bit
  hcard : Fintype.card H = 8192
  hdegree : degree 3 q
  hmask : ∀ x s, ((walsh F (encode (b+E (x,s))).val/32 : Int):Bit)=s*q x
  hweight : 1024 ≤ weight q ∧ weight q < 2048

attribute [instance] Chart.groupH Chart.moduleH Chart.finiteH

theorem candidate_chart (F : Word → Int)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a ∈ labels, F a%2=w a%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh F a) :
    (∀ a ∈ labels, walsh F a%64=0) ∨ Nonempty (Chart F) := by
  classical
  rcases QuarticCaseExclude.candidate_hyperplane F h0 hpar hcap hpos with h | h
  · exact Or.inl h
  right
  obtain ⟨g,b,H,J,hHJ,hdeg,hg,hzero,hJ,hlo,hhi⟩ := h
  let : Fintype H := Fintype.ofFinite _
  let : Fintype J := Fintype.ofFinite _
  let E := H.prodEquivOfIsCompl J hHJ
  have hJ' : Fintype.card J = 2 := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨j,hj⟩ := CubicPlane.exists_outside ({0} : Finset J) (by simp [hJ'])
  have hj' : j≠0 := by simpa using hj
  have hcases (y : J) : y=0 ∨ y=j := by
    have hAll : ({0,j} : Finset J) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,hJ',Finset.card_pair (Ne.symm hj')]
    have h := Finset.mem_univ y
    rw [← hAll] at h
    simpa only [Finset.mem_insert,Finset.mem_singleton] using h
  let A := CubicPlane.onBit j (binary_add_self j)
  have hA0 : A 0=0 := map_zero _
  have hA1 : A 1=j := by
    change (if (1:Bit)=0 then 0 else j)=j
    exact ite_eq_right (by decide)
  have hAi : Function.Injective A := by
    have hh (s : Bit) : s=0 ∨ s=1 := by revert s; decide
    intro s t he
    rcases hh s with rfl|rfl <;> rcases hh t with rfl|rfl <;> simp_all
  have hAs : Function.Surjective A := by
    intro y
    rcases hcases y with rfl|rfl
    · exact ⟨0,hA0⟩
    · exact ⟨1,hA1⟩
  let E' : H×Bit ≃+ V :=
    (AddEquiv.prodCongr (AddEquiv.refl H) (AddEquiv.ofBijective A ⟨hAi,hAs⟩)).trans E.toAddEquiv
  have hE (x : H) (t : Bit) : E' (x,t)=E (x,A t) := rfl
  let q (x : H) := g (b+E' (x,1))
  have hc : Fintype.card H = 8192 := by
    have h := Fintype.card_congr E'.toEquiv
    rw [Fintype.card_prod,ZMod.card,← Nat.card_eq_fintype_card (α:=V),AffineFibers.ambient_card] at h
    omega
  have hbase (x : H) : g (b+E' (x,0))=0 := by
    rw [hE,hA0,Submodule.coe_prodEquivOfIsCompl']
    simpa using hzero x
  let q' (p : H×Bit) := g (b+E' p)
  have hd : degree 4 q' := degree_affine_pull 4 hdeg E'.toAddMonoidHom b
  have hq : degree 3 q := by
    have h := slice_degree_drop 3 hd (AddMonoidHom.inl H Bit) 0
      (fun x => by simpa using hbase x) (0,1)
    simpa using h
  have htab (x : H) (s : Bit) : q' (x,s)=s*q x := by
    have ht : ∀ s : Bit, s=0 ∨ s=1 := by decide
    rcases ht s with rfl|rfl
    · simpa only [zero_mul] using hbase x
    · simp only [one_mul,q',q]
  have hw : weight q'=weight g :=
    CubicCoordinates.weight_congr g (E'.toEquiv.trans (Equiv.addLeft b))
  have htabw (s : Bit) : weight (fun x : H => q' (x,s)) = if s=1 then weight q else 0 := by
    simp only [htab]
    have ht : ∀ s : Bit, s=0 ∨ s=1 := by decide
    rcases ht s with rfl|rfl <;> simp [weight,show (0:Bit)≠1 by decide]
  have hwq : weight q=weight g := by
    rw [← hw,SliceSurplus.weight_sum]
    simp [htabw]
  refine ⟨{H:=H, E:=E', b:=b, q:=q, hcard:=hc, hdegree:=hq, hmask:=?_, hweight:=by omega}⟩
  intro x t
  exact (hg _).symm.trans (htab x t)

#print axioms candidate_chart
end Zaremsky.QuarticChart
