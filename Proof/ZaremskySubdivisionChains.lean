import ZaremskyChainLift
import ZaremskyLatticeChains
import Mathlib.Data.Finset.Max

namespace Zaremsky.Simplicial.FiniteSupport
variable {V : Type} (K : Complex V)

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T

def flagUnion (s : Finset (NonemptyFace K)) : Finset V :=
  s.biUnion Subtype.val

theorem mem_flagUnion {s : Finset (NonemptyFace K)} {v : V} :
    v ∈ flagUnion K s ↔ ∃ a ∈ s, v ∈ a.val := Finset.mem_biUnion

theorem flagUnion_mono {s t : Finset (NonemptyFace K)} (h : s ⊆ t) :
    flagUnion K s ⊆ flagUnion K t := by
  intro v hv
  obtain ⟨a,ha,hva⟩ := (mem_flagUnion K).mp hv
  exact (mem_flagUnion K).mpr ⟨a,h ha,hva⟩

theorem flagUnion_face (s : Finset (NonemptyFace K)) (hs : (subdivision K).face s) :
    K.face (flagUnion K s) := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨a,ha,hm⟩ := Finset.exists_max_image s (fun b => b.val.card) h
    apply K.down a.property.1
    intro v hv
    obtain ⟨b,hb,hbv⟩ := (mem_flagUnion K).mp hv
    rcases hs b hb a ha with hba | hab
    · exact hba hbv
    · exact (Finset.eq_of_subset_of_card_le hab (hm b hb)) ▸ hbv
  · have he := Finset.not_nonempty_iff_eq_empty.mp h
    simpa [flagUnion,he] using K.empty

theorem flagUnion_nonempty {s : Finset (NonemptyFace K)} (h : s.Nonempty) :
    (flagUnion K s).Nonempty := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨v,hv⟩ := a.property.2
  exact ⟨v,(mem_flagUnion K).mpr ⟨a,ha,hv⟩⟩

def collapseMap : Map (subdivision K) K where
  toFun a := a.property.2.choose
  face s _ hs := by
    apply K.down (flagUnion_face K s hs)
    intro v hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
    exact (mem_flagUnion K).mpr ⟨a,ha,a.property.2.choose_spec⟩

theorem collapse_image (s : Finset (NonemptyFace K)) :
    s.image (collapseMap K).toFun ⊆ flagUnion K s := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hv
  exact (mem_flagUnion K).mpr ⟨a,ha,a.property.2.choose_spec⟩

theorem collapse_supported {s : Finset (NonemptyFace K)} (x : Chain (subdivision K) n)
    (hx : Supported s x) : Supported (flagUnion K s) (push (collapseMap K) n x) := by
  rw [← extend_identity (push (collapseMap K) n)]
  apply extend_support
  intro a ha b hb
  change push (collapseMap K) n (Finsupp.single a 1) b ≠ 0 at hb
  rw [push_single] at hb
  by_cases he : a.val.image (collapseMap K).toFun = b.val
  · rw [← he]
    exact (collapse_image K a.val).trans (flagUnion_mono K (hx a ha))
  · simp [he] at hb

variable [Finite V]

def subfaces (s : Finset V) : Finset (NonemptyFace K) :=
  Finset.univ.filter (fun u => u.val ⊆ s)

@[simp] theorem mem_subfaces {s : Finset V} {u : NonemptyFace K} :
    u ∈ subfaces K s ↔ u.val ⊆ s := by simp [subfaces]

theorem subfaces_mono {s t : Finset V} (h : s ⊆ t) : subfaces K s ⊆ subfaces K t :=
  fun _ hu => (mem_subfaces K).mpr (((mem_subfaces K).mp hu).trans h)

theorem fill_subdivision (s : Finset V) (hs : K.face s) (hn : s.Nonempty)
    (n : Nat) (x : Chain (subdivision K) n) (hx : Supported (subfaces K s) x) (hc : Cycle x) :
    ∃ y : Chain (subdivision K) (n+1), Supported (subfaces K s) y ∧ d (subdivision K) n y = x := by
  letI : DecidableEq (NonemptyFace K) := Classical.decEq _
  let v : NonemptyFace K := ⟨s,hs,hn⟩
  refine fill_conical (subfaces K s) v ((mem_subfaces K).mpr (Finset.Subset.refl _)) ?_ x hx hc
  intro u hu hsub a ha b hb
  rcases Finset.mem_insert.mp ha with rfl | ha'
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr ((mem_subfaces K).mp (hsub hb'))
  · rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact Or.inl ((mem_subfaces K).mp (hsub ha'))
    · exact hu a ha' b hb'

def subdivisionCarrier : Carrier K (subdivision K) where
  obj := subfaces K
  mono _ h := subfaces_mono K h
  fill := fill_subdivision K

def subdivide : ChainMap K (subdivision K) := chainLift (subdivisionCarrier K)

theorem subdivide_support {s : Finset V} (hs : K.face s) (x : Chain K n)
    (hx : Supported s x) : Supported (subfaces K s) ((subdivide K).app n x) :=
  carried_apply (subdivisionCarrier K) (subdivide K) (chainLift_carried _) hs x hx

def sdHomCarrier : Carrier (subdivision K) (subdivision K) where
  obj s := subfaces K (flagUnion K s)
  mono _ h := subfaces_mono K (flagUnion_mono K h)
  fill s hs hn := fill_subdivision K _ (flagUnion_face K s hs) (flagUnion_nonempty K hn)

theorem sdHom_composite (x : Chain (subdivision K) n) (hx : Cycle x) :
    ∃ y : Chain (subdivision K) (n+1),
      d (subdivision K) n y = (subdivide K).app n (push (collapseMap K) n x) + x := by
  let f := (subdivide K).comp (simplicialChainMap (collapseMap K))
  let g := simplicialChainMap (identityMap (subdivision K))
  have hf : Carried (sdHomCarrier K) f := by
    intro n a c
    exact subdivide_support K (flagUnion_face K _ a.property.1) _
      (collapse_supported K _ (supported_single a c (Finset.Subset.refl _)))
  have hg : Carried (sdHomCarrier K) g := by
    letI : DecidableEq (NonemptyFace K) := Classical.decEq _
    apply push_carried
    intro s hs
    change s.image id ⊆ subfaces K (flagUnion K s)
    rw [Finset.image_id]
    intro a ha
    apply (mem_subfaces K).mpr
    intro b hb
    exact (mem_flagUnion K).mpr ⟨a,ha,hb⟩
  have h0 : f.app 0 = g.app 0 := by
    change ((subdivide K).app 0).comp (push (collapseMap K) 0) =
      push (identityMap (subdivision K)) 0
    rw [subdivide,chainLift_augment,push_augment,push_augment]
    apply Finsupp.addHom_ext
    intro a c
    simp only [AddMonoidHom.comp_apply,augment_single]
  obtain ⟨y,hy⟩ := carrier_homologous (sdHomCarrier K) f g hf hg h0 x hx
  use y
  change _ = (subdivide K).app n (push (collapseMap K) n x) + push (identityMap (subdivision K)) n x at hy
  rwa [push_identity,AddMonoidHom.id_apply] at hy

/-- Acyclicity of the original complex implies acyclicity of its barycentric subdivision. -/
theorem subdivision_acyclic (h : Acyclic K) : Acyclic (subdivision K) := by
  intro n x hx
  obtain ⟨y,hy⟩ := h n _ (push_cycle (collapseMap K) x hx)
  obtain ⟨z,hz⟩ := sdHom_composite K x hx
  refine ⟨z + (subdivide K).app (n+1) y,?_⟩
  rw [map_add,hz,← (subdivide K).comm_apply,hy,add_comm _ x,add_assoc,add_self_chain,add_zero]


def origHomCarrier : Carrier K K where
  obj s := s
  mono _ h := h
  fill s hs hn _ := fill_supported s hs hn.choose hn.choose_spec

theorem origHom_composite (x : Chain K n) (hx : Cycle x) :
    ∃ y : Chain K (n+1),
      d K n y = push (collapseMap K) n ((subdivide K).app n x) + x := by
  let f := (simplicialChainMap (collapseMap K)).comp (subdivide K)
  let g := simplicialChainMap (identityMap K)
  have hf : Carried (origHomCarrier K) f := by
    intro n a c
    apply supported_mono
      (collapse_supported K _ (subdivide_support K a.property.1 _
        (supported_single a c (Finset.Subset.refl _))))
    intro v hv
    obtain ⟨u, hu, hvu⟩ := (mem_flagUnion K).mp hv
    exact ((mem_subfaces K).mp hu) hvu
  have hg : Carried (origHomCarrier K) g := by
    apply push_carried
    intro s hs
    change s.image id ⊆ s
    rw [Finset.image_id]
  have h0 : f.app 0 = g.app 0 := by
    change (push (collapseMap K) 0).comp ((subdivide K).app 0) = push (identityMap K) 0
    rw [subdivide,chainLift_augment,push_augment,push_augment]
    apply Finsupp.addHom_ext
    intro a c
    simp only [AddMonoidHom.comp_apply,augment_single]
  obtain ⟨y,hy⟩ := carrier_homologous (origHomCarrier K) f g hf hg h0 x hx
  use y
  change _ = push (collapseMap K) n ((subdivide K).app n x) + push (identityMap K) n x at hy
  rwa [push_identity,AddMonoidHom.id_apply] at hy

theorem original_acyclic (h : Acyclic (subdivision K)) : Acyclic K := by
  intro n x hx
  obtain ⟨y,hy⟩ := h n _ ((subdivide K).chain_cycle x hx)
  obtain ⟨z,hz⟩ := origHom_composite K x hx
  refine ⟨z + push (collapseMap K) (n+1) y,?_⟩
  have hh := DFunLike.congr_fun (push_comm (collapseMap K) n) y
  change push (collapseMap K) n (d (subdivision K) n y) = d K n (push (collapseMap K) (n+1) y) at hh
  rw [map_add,hz,← hh,hy]
  change (_ + x) + push (collapseMap K) n ((subdivide K).app n x) = x
  rw [add_comm _ x,add_assoc,add_self_chain,add_zero]

/-- Barycentric subdivision preserves and reflects augmented mod-two acyclicity. -/
theorem subdivision_acyclic_iff : Acyclic (subdivision K) ↔ Acyclic K :=
  ⟨original_acyclic K,subdivision_acyclic K⟩

#print axioms subdivision_acyclic_iff
end
end Zaremsky.Simplicial.FiniteSupport


namespace Zaremsky.BoxSmith
open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport

theorem original_manhattan_box_nonacyclic (rigid : FourierRigidity) :
    ¬ FiniteSupport.Acyclic (cliqueComplex adjacent) := by
  intro h
  exact box_subdivision_nonacyclic rigid (finite_acyclic _ (subdivision_acyclic _ h))


noncomputable def boxInclusion : Map (cliqueComplex adjacent) (cliqueComplex latticeAdj) where
  toFun := latticePoint
  face s _ hs a ha b hb := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact embedding_preserves_edges p q (hs p hp q hq)

noncomputable def boxClipping : Map (cliqueComplex latticeAdj) (cliqueComplex adjacent) where
  toFun := clip
  face s _ hs a ha b hb := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hb
    exact clipping_preserves_edges p q (hs p hp q hq)

/-- Conditional on the arithmetic rigidity lemma, the original, unsubdivided
Manhattan lattice Rips complex has a nonbounding finite mod-two cycle. -/
theorem original_manhattan_lattice_nonacyclic (rigid : FourierRigidity) :
    ¬ FiniteSupport.Acyclic (cliqueComplex latticeAdj) := by
  intro h
  apply original_manhattan_box_nonacyclic rigid
  exact retract_acyclic boxInclusion boxClipping clip_retract h

#print axioms original_manhattan_box_nonacyclic
#print axioms original_manhattan_lattice_nonacyclic
end Zaremsky.BoxSmith
