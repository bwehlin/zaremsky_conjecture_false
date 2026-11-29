import ZaremskyFlagSmith

/-! Conditional counterexample principle for a finite clique complex. -/
namespace Zaremsky.Simplicial

def cliqueComplex {V : Type} (adj : V → V → Prop) : Complex V where
  face s := ∀ a ∈ s, ∀ b ∈ s, adj a b
  empty := by simp
  down h hs a ha b hb := h a (hs ha) b (hs hb)

abbrev NonemptyFace {V : Type} (K : Complex V) :=
  {s : Finset V // K.face s ∧ s.Nonempty}

noncomputable instance {V : Type} [Finite V] (K : Complex V) : Fintype (NonemptyFace K) := by
  classical
  letI := Fintype.ofFinite V
  exact Subtype.fintype _

def subdivision {V : Type} (K : Complex V) : Complex (NonemptyFace K) :=
  flags (fun a b => a.val ⊆ b.val)

structure OrbitActions (V I : Type) (adj : V → V → Prop) where
  e : I → (V ≃ V)
  id : I
  identity : ∀ a, e id a = a
  comp : I → I → I
  compose : ∀ i j a, e (comp i j) a = e i (e j a)
  invol : ∀ i a, e i (e i a) = a
  commute : ∀ i j a, e i (e j a) = e j (e i a)
  isometry : ∀ i a b, adj (e i a) (e i b) ↔ adj a b

namespace OrbitActions

variable {V I : Type} {adj : V → V → Prop} (G : OrbitActions V I adj)

private def faceAct (i : I) (a : NonemptyFace (cliqueComplex adj)) :
    NonemptyFace (cliqueComplex adj) :=
  ⟨a.val.map (G.e i).toEmbedding, by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact (G.isometry i u v).2 (a.property.1 u hu v hv),
    a.property.2.map⟩

private theorem faceAct_invol (i : I) (a : NonemptyFace (cliqueComplex adj)) :
    G.faceAct i (G.faceAct i a) = a := by
  apply Subtype.ext
  change (a.val.map (G.e i).toEmbedding).map (G.e i).toEmbedding = a.val
  rw [Finset.map_map]
  have h : (G.e i).toEmbedding.trans (G.e i).toEmbedding = Function.Embedding.refl V := by
    ext a
    exact G.invol i a
  simp [h]

private def flagAct (i : I) :
    RankedAction (fun (a b : NonemptyFace (cliqueComplex adj)) => a.val ⊆ b.val)
      (fun a => a.val.card) where
  e := ⟨G.faceAct i, G.faceAct i, G.faceAct_invol i, G.faceAct_invol i⟩
  inv := G.faceAct_invol i
  rel _ _ := Finset.map_subset_map
  size _ := Finset.card_map _

private theorem flagAct_commute (i j : I) (a : NonemptyFace (cliqueComplex adj)) :
    (G.flagAct i).e ((G.flagAct j).e a) = (G.flagAct j).e ((G.flagAct i).e a) := by
  apply Subtype.ext
  change (a.val.map (G.e j).toEmbedding).map (G.e i).toEmbedding =
    (a.val.map (G.e i).toEmbedding).map (G.e j).toEmbedding
  rw [Finset.map_map, Finset.map_map]
  have h : (G.e j).toEmbedding.trans (G.e i).toEmbedding =
      (G.e i).toEmbedding.trans (G.e j).toEmbedding := by
    ext a
    exact G.commute i j a
  rw [h]

noncomputable def orbit [Fintype I] (v : V) : Finset V := by
  classical
  exact Finset.univ.image (fun i => G.e i v)

theorem mem_orbit [Fintype I] (a v : V) : a ∈ G.orbit v ↔ ∃ i, G.e i v = a := by
  classical
  simp [orbit]

theorem self_mem_orbit [Fintype I] (v : V) : v ∈ G.orbit v :=
  (G.mem_orbit v v).mpr ⟨G.id, G.identity v⟩

noncomputable def orbitFace [Fintype I] (v : V)
    (h : ∀ i j, adj (G.e i v) (G.e j v)) : NonemptyFace (cliqueComplex adj) :=
  ⟨G.orbit v, by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := (G.mem_orbit a v).mp ha
    obtain ⟨j, rfl⟩ := (G.mem_orbit b v).mp hb
    exact h i j, ⟨v, G.self_mem_orbit v⟩⟩

private theorem orbit_fixed [Fintype I] (v : V)
    (h : ∀ i j, adj (G.e i v) (G.e j v)) (i : I) :
    (G.flagAct i).e (G.orbitFace v h) = G.orbitFace v h := by
  classical
  apply Subtype.ext
  change (G.orbit v).map (G.e i).toEmbedding = G.orbit v
  ext a
  constructor
  · intro hma
    obtain ⟨b,hb, rfl⟩ := Finset.mem_map.mp hma
    obtain ⟨j, rfl⟩ := (G.mem_orbit b v).mp hb
    exact (G.mem_orbit _ _).mpr ⟨G.comp i j, G.compose i j v⟩
  · intro ha
    obtain ⟨j, rfl⟩ := (G.mem_orbit a v).mp ha
    refine Finset.mem_map.mpr ⟨G.e (G.comp i j) v, (G.mem_orbit _ _).mpr ⟨_,rfl⟩, ?_⟩
    change G.e i (G.e (G.comp i j) v) = G.e j v
    rw [G.compose, G.invol]

/-- Nonacyclicity of the subdivision of a finite clique complex whenever
admissible corner and noncorner orbits exist but no such orbits combine
in a single clique. This is the form used by the Manhattan box. -/
theorem subdiv_nonacyclic_of_orbits [Finite V] [Fintype I] (corner : V → Bool)
    (c n : V) (hc : corner c = true) (hn : corner n = false)
    (invariant : ∀ i a, corner (G.e i a) = corner a)
    (cOrbit : ∀ i j, adj (G.e i c) (G.e j c))
    (nOrbit : ∀ i j, adj (G.e i n) (G.e j n))
    (sep : ∀ a b, corner a = true → corner b = false →
      ∃ i j, ¬ adj (G.e i a) (G.e j b)) :
    ¬ (subdivision (cliqueComplex adj)).Acyclic := by
  classical
  let en := Fintype.equivFin I
  let index := en.symm
  let p (a : NonemptyFace (cliqueComplex adj)) : Bool :=
    decide (∃ x ∈ a.val, corner x = true)
  have hp₀ : p (G.orbitFace n nOrbit) = false := by
    apply decide_eq_false
    rintro ⟨x,hx,hcx⟩
    obtain ⟨i, rfl⟩ := (G.mem_orbit x n).mp hx
    rw [invariant i n, hn] at hcx
    contradiction
  have hp₁ : p (G.orbitFace c cOrbit) = true :=
    decide_eq_true ⟨c, G.self_mem_orbit c, hc⟩
  refine flags_nonacyclic_of_split
    (fun (a b : NonemptyFace (cliqueComplex adj)) => a.val ⊆ b.val)
    (fun a => a.val.card) (fun _ => Finset.Subset.rfl)
    (fun a b h he => Subtype.ext (Finset.eq_of_subset_of_card_le h he.ge))
    (Fintype.card I) (fun i => G.flagAct (index i)) (fun i j => G.flagAct_commute (index i) (index j))
    p (G.orbitFace n nOrbit) (G.orbitFace c cOrbit) hp₀ hp₁
    (fun i => G.orbit_fixed n nOrbit (index i)) (fun i => G.orbit_fixed c cOrbit (index i)) ?_
  intro a b _ hb hab
  have uniform (x y : V) (hx : x ∈ b.val) (hy : y ∈ b.val)
      (hcx : corner x = true) : corner y = true := by
    cases hyc : corner y with
    | true => rfl
    | false =>
      obtain ⟨i,j,hij⟩ := sep x y hcx hyc
      have closed (k : I) (z : V) (hz : z ∈ b.val) : G.e k z ∈ b.val := by
        have he : (G.flagAct k).e b = b := by simpa [index] using hb (en k)
        have hmap : b.val.map (G.e k).toEmbedding = b.val :=
          congrArg (fun t : NonemptyFace (cliqueComplex adj) => t.val) he
        rw [← hmap]
        exact Finset.mem_map_of_mem _ hz
      exact False.elim (hij (b.property.1 _ (closed i x hx) _ (closed j y hy)))
  cases ha : p a with
  | true =>
    have h : ∃ x ∈ a.val, corner x = true := of_decide_eq_true ha
    obtain ⟨x,hx,hcx⟩ := h
    exact (decide_eq_true ⟨x,hab hx,hcx⟩).symm
  | false =>
    cases hh : p b with
    | false => rfl
    | true =>
      obtain ⟨x,hx,hcx⟩ : ∃ x ∈ b.val, corner x = true := of_decide_eq_true hh
      obtain ⟨y,hy⟩ := a.property.2
      have h : p a = true := decide_eq_true ⟨y,hy,uniform x y hx (hab hy) hcx⟩
      rw [ha] at h
      contradiction

#print axioms subdiv_nonacyclic_of_orbits

end OrbitActions
end Zaremsky.Simplicial
