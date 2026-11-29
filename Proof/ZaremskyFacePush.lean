import ZaremskyBoxSmith

namespace Zaremsky.Simplicial.FacePush
open scoped BigOperators

variable {V W : Type} [DecidableEq V] [DecidableEq W]

private theorem of_erase {f : V → W} {s : Finset V} {x : V} (hx : x∈s)
    (h : Set.InjOn f s) :
    (s.erase x).image f = (s.image f).erase (f x) := by
  ext y
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨z,⟨hz,hzs⟩,rfl⟩
    exact ⟨fun e => hz (h hzs hx e),z,hzs,rfl⟩
  · rintro ⟨hy,z,hzs,rfl⟩
    exact ⟨z,⟨fun e => hy (congrArg f e),hzs⟩,rfl⟩

/-- Coefficient identity for the mod-two pushforward of a simplex.
If one pair of vertices is identified, exactly two deletions can
survive and their contributions cancel. -/
theorem incidence (f : V → W) (s : Finset V) (t : Finset W)
    (hcard : s.card = t.card+1) :
    (∑ x ∈ s, (if (s.erase x).image f = t then 1 else 0 : ZMod 2)) =
      if (s.image f).card = s.card ∧ t ⊆ s.image f then 1 else 0 := by
  classical
  by_cases hinj : Set.InjOn f s
  · have hi := Finset.card_image_of_injOn hinj
    by_cases ht : t ⊆ s.image f
    · rw [ite_eq_left ⟨hi,ht⟩]
      have hdiff : ((s.image f) \ t).card=1 := by
        rw [Finset.card_sdiff_of_subset ht,hi,hcard]; omega
      obtain ⟨y,hy⟩ := Finset.card_eq_one.mp hdiff
      have hy' : y ∈ s.image f ∧ y ∉ t := by
        apply Finset.mem_sdiff.mp
        rw [hy]
        simp
      obtain ⟨x,hx,hfx⟩ := Finset.mem_image.mp hy'.1
      have hdel : (s.image f).erase y = t := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          by_contra hz'
          have hm := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase hz,hz'⟩
          rw [hy,Finset.mem_singleton] at hm
          exact (Finset.mem_erase.mp hz).1 hm
        · rw [Finset.card_erase_of_mem hy'.1,hi,hcard]; omega
      rw [Finset.sum_eq_single x]
      · rw [of_erase hx hinj,hfx,hdel,ite_eq_left rfl]
      · intro z hz hne
        apply ite_eq_right
        intro he
        have hz' : f x ∈ (s.erase z).image f :=
          Finset.mem_image_of_mem f (Finset.mem_erase.mpr ⟨Ne.symm hne,hx⟩)
        rw [he,hfx] at hz'
        exact hy'.2 hz'
      · exact fun he => (he hx).elim
    · rw [ite_eq_right (fun h => ht h.2)]
      apply Finset.sum_eq_zero
      intro x hx
      apply ite_eq_right
      intro he
      exact ht (he ▸ Finset.image_subset_image (Finset.erase_subset x s))
  · have hneq := fun h => hinj (Finset.card_image_iff.mp h)
    rw [ite_eq_right (fun h => hneq h.1)]
    by_cases hnone : ∃ x∈s, (s.erase x).image f = t
    · obtain ⟨x,hxs,hx⟩ := hnone
      have hi : Set.InjOn f (s.erase x) := by
        apply Finset.card_image_iff.mp
        rw [hx,Finset.card_erase_of_mem hxs,hcard]
        omega
      have hex : ∃ y ∈ s.erase x, f y = f x := by
        by_contra! hh
        apply hinj
        intro u hu v hv huv
        by_cases hu' : u=x
        · by_cases hv' : v=x
          · exact hu'.trans hv'.symm
          · exact (hh v (Finset.mem_erase.mpr ⟨hv',hv⟩) (hu'.symm ▸ huv.symm)).elim
        · by_cases hv' : v=x
          · exact (hh u (Finset.mem_erase.mpr ⟨hu',hu⟩) (hv' ▸ huv)).elim
          · exact hi (Finset.mem_erase.mpr ⟨hu',hu⟩) (Finset.mem_erase.mpr ⟨hv',hv⟩) huv
      obtain ⟨y,hys,hy⟩ := hex
      have hyx : y ≠ x := (Finset.mem_erase.mp hys).1
      have hym : y ∈ s := Finset.mem_of_mem_erase hys
      have hs : s.image f = t := by
        apply Finset.Subset.antisymm
        · intro z hz
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
          by_cases hu' : u=x
          · rw [hu',← hy,← hx]
            exact Finset.mem_image_of_mem _ hys
          · rw [← hx]
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hu',hu⟩)
        · exact hx ▸ Finset.image_subset_image (Finset.erase_subset _ _)
      have hdel : (s.erase y).image f = t := by
        rw [← hx]
        ext z
        constructor
        · intro hz
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
          by_cases he : u=x
          · rw [he,← hy]
            exact Finset.mem_image_of_mem _ hys
          · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he,Finset.mem_of_mem_erase hu⟩)
        · intro hz
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
          by_cases he : u=y
          · rw [he,hy]
            exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hyx,hxs⟩)
          · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he,Finset.mem_of_mem_erase hu⟩)
      have ht (u : V) (hu : u∈s) : (s.erase u).image f=t ↔ u=x ∨ u=y := by
        constructor
        · intro h
          by_contra! hh
          have hi' : Set.InjOn f (s.erase u) := by
            apply Finset.card_image_iff.mp
            rw [h,Finset.card_erase_of_mem hu,hcard]; omega
          exact hyx (hi' (Finset.mem_erase.mpr ⟨Ne.symm hh.2,hym⟩)
            (Finset.mem_erase.mpr ⟨Ne.symm hh.1,hxs⟩) hy)
        · rintro (rfl | rfl)
          · exact hx
          · exact hdel
      have he : s.filter (fun u => (s.erase u).image f=t) = {x,y} := by
        ext u
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨hu,h⟩
          simpa using (ht u hu).mp h
        · intro h
          simp only [Finset.mem_insert,Finset.mem_singleton] at h
          rcases h with rfl|rfl
          · exact ⟨hxs,hx⟩
          · exact ⟨hym,hdel⟩
      rw [← Finset.sum_filter,he,Finset.sum_insert (by simpa using Ne.symm hyx),Finset.sum_singleton]
      decide
    · push Not at hnone
      exact Finset.sum_eq_zero (fun x hx => ite_eq_right (hnone x hx))

#print axioms incidence
end Zaremsky.Simplicial.FacePush
