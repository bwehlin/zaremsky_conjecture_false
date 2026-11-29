import ZaremskyFiniteSupportChains

namespace Zaremsky.Simplicial.FiniteSupport
open scoped BigOperators

variable {V : Type} (K : Complex V) [Finite V]

noncomputable section
local instance faceFintype (n : Nat) : Fintype (K.Face n) := by
  classical
  letI := Fintype.ofFinite V
  exact Subtype.fintype _

theorem finite_d (n : Nat) (x : Chain K (n+1)) (a : K.Face n) :
    d K n x a = K.d n (fun b => x b) a := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single x]
  rw [map_sum,Finsupp.finsetSum_apply]
  simp only [d_coeff]
  unfold Complex.d
  rfl

theorem finite_acyclic (h : Acyclic K) : K.Acyclic := by
  classical
  intro n x hx
  let w : Chain K n := Finsupp.equivFunOnFinite.symm x
  have hw (a : K.Face n) : w a = x a := rfl
  have hc : Cycle w := by
    cases n with
    | zero => trivial
    | succ n =>
      ext a
      change d K n w a=0
      rw [finite_d K]
      exact congrFun hx a
  obtain ⟨y,hy⟩ := h n w hc
  refine ⟨fun a => y a,?_⟩
  funext a
  rw [← finite_d K,hy,hw]

end
end Zaremsky.Simplicial.FiniteSupport

namespace Zaremsky.BoxSmith
open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport

noncomputable section
def embedChainMap :
    Map (subdivision (cliqueComplex adjacent)) (subdivision (cliqueComplex latticeAdj)) :=
  ⟨embedClique,by
    intro s _ hs
    have h := subdivision_retraction.1 s hs
    unfold imageC at h
    convert h using 1
    congr 1
    exact Subsingleton.elim _ _⟩

def clipChainMap :
    Map (subdivision (cliqueComplex latticeAdj)) (subdivision (cliqueComplex adjacent)) :=
  ⟨clipClique,by
    intro s _ hs
    have h := subdivision_retraction.2.1 s hs
    unfold imageC at h
    convert h using 1
    congr 1
    exact Subsingleton.elim _ _⟩

set_option maxRecDepth 4096 in
/-- Conditional on Fourier rigidity, the infinite lattice subdivision
has a nonbounding finitely supported mod-two cycle. -/
theorem original_lattice_subdivision_nonacyclic (rigid : FourierRigidity) :
    ¬ FiniteSupport.Acyclic (subdivision (cliqueComplex latticeAdj)) := by
  intro h
  apply box_subdivision_nonacyclic rigid
  have hret : Function.LeftInverse clipChainMap.toFun embedChainMap.toFun := by
    intro a
    change clipClique (embedClique a) = a
    exact clipClique_retract a
  have hbox : FiniteSupport.Acyclic (subdivision (cliqueComplex adjacent)) :=
    @retract_acyclic (NonemptyFace (cliqueComplex adjacent))
      (NonemptyFace (cliqueComplex latticeAdj))
      (subdivision (cliqueComplex adjacent)) (subdivision (cliqueComplex latticeAdj))
      embedChainMap clipChainMap hret h
  exact finite_acyclic (subdivision (cliqueComplex adjacent)) hbox

#print axioms original_lattice_subdivision_nonacyclic
end
end Zaremsky.BoxSmith
