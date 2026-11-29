import ZaremskyOutsideDirections

namespace Zaremsky.FlatOutsideRecovery
open scoped BigOperators
open Zaremsky.AffineBaseline

variable {I G : Type*} [Fintype I] [DecidableEq G] [AddCommGroup G] [Module Bit G]

noncomputable def outSlots (v : I→G) (p : G→+Bit) : Finset I :=
  Finset.univ.filter (fun i => p (v i)=1)

noncomputable def inSlots (v : I→G) (p : G→+Bit) : Finset I :=
  Finset.univ.filter (fun i => p (v i)=0)

noncomputable def outTypes (v : I→G) (p : G→+Bit) : Finset G :=
  (outSlots v p).image v

noncomputable def inTypes (v : I→G) (p : G→+Bit) : Finset G :=
  (inSlots v p).image v

noncomputable def rep (v : I→G) (i : I) : Finset G := by
  classical
  exact TypeRecovery.reps (fun x : {j // j≠i} => v x.val) (v i)

omit [Module Bit G] in
theorem rep_hit (v : I→G) (i : I) (x : G) (hx : x∈rep v i) :
    (∃ j≠i, v j=x) ∧ (∃ j≠i,v j=x+v i) := by
  unfold rep TypeRecovery.reps at hx
  obtain ⟨h₁,h₂,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp h₁
  obtain ⟨b,_,hb⟩ := Finset.mem_image.mp h₂
  exact ⟨⟨a.val,a.property,ha⟩,⟨b.val,b.property,hb⟩⟩

theorem rep_not_flip (v : I→G) (i : I) {x y : G} (hx : x∈rep v i) (hy : y∈rep v i) :
    x≠y+v i := by
  intro he
  unfold rep TypeRecovery.reps at hx hy
  have h₁ := (Finset.mem_filter.mp hx).2.2
  have h₂ := (Finset.mem_filter.mp hy).2.2
  rw [he,add_assoc,CubicNormalForm.binary_add_self,add_zero] at h₁
  omega

theorem choice_inj (v : I→G) (i : I) (f : G→G)
    (h : ∀ a∈rep v i,f a=a ∨ f a=a+v i) :
    Set.InjOn f ↑(rep v i) := by
  intro a ha b hb he
  rcases h a ha with h₁|h₁ <;> rcases h b hb with h₂|h₂ <;> rw [h₁,h₂] at he
  · exact he
  · exact ((rep_not_flip v i ha hb) he).elim
  · exact ((rep_not_flip v i hb ha) he.symm).elim
  · exact add_right_cancel he

/-- For an outside slot, the occupied opposite endpoints give
at least four distinct partner types. If that slot is the only copy
of its type, each of those partners is a different type. -/
theorem outside_partners (v : I→G) (p : G→+Bit) (i : I) (hi : p (v i)=1)
    (hR : 4≤(rep v i).card) :
    ∃ S : Finset G, 4≤S.card ∧ S⊆outTypes v p ∧
      (∀ a∈S,v i+a∈inTypes v p) ∧
      (v i∈S → ∃ j≠i,v j=v i) := by
  classical
  let f (a : G) := if p a=1 then a else a+v i
  let S := (rep v i).image f
  have hf (a : G) (_ : a∈rep v i) : f a=a ∨ f a=a+v i := by
    dsimp [f]
    split <;> simp
  have hc : 4≤S.card := by
    dsimp [S]
    rwa [Finset.card_image_of_injOn (choice_inj v i f hf)]
  have hbit : ∀ z : Bit,z=0 ∨ z=1 := by decide
  have hδ (a : G) (ha : a∈rep v i) :
      (∃ j≠i, v j=f a ∧ p (v j)=1) ∧
      ∃ j≠i, v j=v i+f a ∧ p (v j)=0 := by
    obtain ⟨⟨j,hj,hj'⟩,⟨l,hl,hl'⟩⟩ := rep_hit v i a ha
    rcases hbit (p a) with hb|hb
    · have H : f a=a+v i := ite_eq_right (by rw [hb]; exact zero_ne_one)
      have H' : v i+f a=a := by rw [H,add_left_comm,CubicNormalForm.binary_add_self,add_zero]
      refine ⟨⟨l,hl,hl'.trans H.symm,by rw [hl',map_add,hb,hi,zero_add]⟩,
        ⟨j,hj,hj'.trans H'.symm,by rw [hj',hb]⟩⟩
    · have H : f a=a := ite_eq_left hb
      refine ⟨⟨j,hj,hj'.trans H.symm,by rw [hj',hb]⟩,⟨l,hl,?_,?_⟩⟩
      · rw [hl',H,add_comm]
      · rw [hl',map_add,hb,hi]
        decide
  refine ⟨S,hc,?_,?_,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,_,hj,hp⟩ := (hδ a ha).1
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hj⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨j,_,hj,hp⟩ := (hδ a ha).2
    exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,hj⟩
  · intro hb
    obtain ⟨a,ha,hb⟩ := Finset.mem_image.mp hb
    obtain ⟨j,hj,hj',_⟩ := (hδ a ha).1
    exact ⟨j,hj,hj'.trans hb⟩

#print axioms outside_partners
end Zaremsky.FlatOutsideRecovery
