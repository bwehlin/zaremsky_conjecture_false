import ZaremskySimplicialBoundary

/-!
Smith's obstruction for the complex of flags of comparable faces.
The rank is cardinality for the nonempty faces of a finite complex.
-/
namespace Zaremsky.Simplicial

variable {V : Type}

def flags (R : V → V → Prop) : Complex V where
  face s := ∀ a ∈ s, ∀ b ∈ s, R a b ∨ R b a
  empty := by simp
  down h hs a ha b hb := h a (hs ha) b (hs hb)

structure RankedAction (R : V → V → Prop) (rank : V → Nat) where
  e : V ≃ V
  inv : ∀ a, e (e a) = a
  rel : ∀ a b, R (e a) (e b) ↔ R a b
  size : ∀ a, rank (e a) = rank a

namespace RankedAction

variable {R : V → V → Prop} {rank : V → Nat} (g : RankedAction R rank)

private theorem map_sq (s : Finset V) :
    (s.map g.e.toEmbedding).map g.e.toEmbedding = s := by
  rw [Finset.map_map]
  have hh : g.e.toEmbedding.trans g.e.toEmbedding = Function.Embedding.refl V := by
    ext a
    exact g.inv a
  simp [hh]

private theorem map_faces (s : Finset V) (hs : (flags R).face s) :
    (flags R).face (s.map g.e.toEmbedding) := by
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
  change R (g.e x) (g.e y) ∨ R (g.e y) (g.e x)
  rw [g.rel, g.rel]
  exact hs x hx y hy

theorem fixed_vertices (hinj : ∀ a b, R a b → rank a = rank b → a = b)
    (s : Finset V) (hs : (flags R).face s) (h : s.map g.e.toEmbedding = s) :
    ∀ a ∈ s, g.e a = a := by
  intro a ha
  have hg : g.e a ∈ s := by
    rw [← h]
    exact Finset.mem_map_of_mem _ ha
  rcases hs a ha (g.e a) hg with h' | h'
  · exact (hinj _ _ h' (g.size a).symm).symm
  · exact hinj _ _ h' (g.size a)

private theorem fix_map {s : Finset V} (h : ∀ a ∈ s, g.e a = a) :
    s.map g.e.toEmbedding = s := by
  ext a
  constructor
  · intro hm
    obtain ⟨b,hb,hba⟩ := Finset.mem_map.mp hm
    change g.e b = a at hba
    rw [h b hb] at hba
    rwa [← hba]
  · intro ha
    exact Finset.mem_map.mpr ⟨a,ha,h a ha⟩

private def onFace (g : RankedAction R rank) {n : Nat} (a : (flags R).Face n) :
    (flags R).Face n :=
  ⟨a.val.map g.e.toEmbedding, g.map_faces a.val a.property.1,
    by rw [Finset.card_map, a.property.2]⟩

private theorem onFace_sq (n : Nat) (a : (flags R).Face n) :
    g.onFace (g.onFace a) = a := Subtype.ext (g.map_sq a.val)

/-- This produces admissibility for all flags, not just for vertices. -/
def involution (hinj : ∀ a b, R a b → rank a = rank b → a = b) :
    (flags R).Involution where
  e n := ⟨g.onFace, g.onFace, g.onFace_sq n, g.onFace_sq n⟩
  invol := g.onFace_sq
  order _ _ := Finset.map_subset_map
  adm := by
    intro n m a b hsub h
    apply Subtype.ext
    have hm : b.val.map g.e.toEmbedding = b.val :=
      congrArg (fun t : (flags R).Face m => t.val) h
    exact g.fix_map (fun a ha => g.fixed_vertices hinj b.val b.property.1 hm a (hsub ha))

theorem commute_involutions (h : RankedAction R rank)
    (hc : ∀ a, g.e (h.e a) = h.e (g.e a))
    (hinj : ∀ a b, R a b → rank a = rank b → a = b) :
    (g.involution hinj).Commutes (flags R) (h.involution hinj) := by
  intro n a
  apply Subtype.ext
  change (a.val.map h.e.toEmbedding).map g.e.toEmbedding =
    (a.val.map g.e.toEmbedding).map h.e.toEmbedding
  rw [Finset.map_map, Finset.map_map]
  have he : h.e.toEmbedding.trans g.e.toEmbedding =
      g.e.toEmbedding.trans h.e.toEmbedding := by
    ext a
    exact hc a
  rw [he]

end RankedAction

/-- Two colors on the common fixed vertices of a finite flag complex
witness nonzero reduced homology if comparability preserves color. -/
theorem flags_nonacyclic_of_split [Finite V] (R : V → V → Prop) (rank : V → Nat)
    (hrefl : ∀ a, R a a) (hinj : ∀ a b, R a b → rank a = rank b → a = b)
    (m : Nat) (g : Fin m → RankedAction R rank)
    (hc : ∀ i j a, (g i).e ((g j).e a) = (g j).e ((g i).e a))
    (p : V → Bool) (u v : V) (hu : p u = false) (hv : p v = true)
    (huf : ∀ i, (g i).e u = u) (hvf : ∀ i, (g i).e v = v)
    (sep : ∀ a b, (∀ i, (g i).e a = a) → (∀ i, (g i).e b = b) →
      R a b → p a = p b) :
    ¬ (flags R).Acyclic := by
  classical
  let f : Fin m → (flags R).Involution := fun i => (g i).involution hinj
  have hcomm (i j : Fin m) : (f i).Commutes (flags R) (f j) :=
    (g i).commute_involutions (g j) (hc i j) hinj
  let sing (a : V) : (flags R).Face 1 :=
    ⟨{a}, by simp only [flags, Finset.mem_singleton]; rintro b rfl c rfl; exact Or.inl (hrefl _),
      Finset.card_singleton _⟩
  let mark (a : (flags R).Face 1) : Bool := decide (∀ b ∈ a.val, p b = true)
  have hsmark (a : V) : mark (sing a) = p a := by
    simp [mark, sing]
  have hsfix (a : V) (h : ∀ i, (g i).e a = a) : ∀ i, (f i).e 1 (sing a) = sing a := by
    intro i
    apply Subtype.ext
    change ({a} : Finset V).map (g i).e.toEmbedding = {a}
    simp [h i]
  refine (flags R).nonacyclic_of_fixed_split m f hcomm mark (sing u) (sing v)
    ((hsmark u).trans hu) ((hsmark v).trans hv) (hsfix u huf) (hsfix v hvf) ?_
  intro b hbf a a' ha ha'
  obtain ⟨u', huur⟩ := Finset.card_eq_one.mp a.property.2
  obtain ⟨v', hvvr⟩ := Finset.card_eq_one.mp a'.property.2
  have eu : a = sing u' := Subtype.ext huur
  have ev : a' = sing v' := Subtype.ext hvvr
  have hub : u' ∈ b.val := ha (by rw [huur]; simp)
  have hvb : v' ∈ b.val := ha' (by rw [hvvr]; simp)
  have hbfix : ∀ x ∈ b.val, ∀ i, (g i).e x = x := by
    intro x hx i
    have he : b.val.map (g i).e.toEmbedding = b.val :=
      congrArg (fun t : (flags R).Face 2 => t.val) (hbf i)
    exact (g i).fixed_vertices hinj b.val b.property.1 he x hx
  rw [eu, ev, hsmark, hsmark]
  rcases b.property.1 u' hub v' hvb with h | h
  · exact sep _ _ (hbfix u' hub) (hbfix v' hvb) h
  · exact (sep _ _ (hbfix v' hvb) (hbfix u' hub) h).symm

#print axioms flags_nonacyclic_of_split

end Zaremsky.Simplicial
