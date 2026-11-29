import ZaremskySliceEnlarge

namespace Zaremsky.RankTwoPolar
open Zaremsky.AffineBaseline

variable {W : Type*} [AddCommGroup W] [Fintype W]

abbrev Form (W : Type*) [AddCommGroup W] := W →+ (W →+ Bit)

omit [Fintype W] in
theorem symmetry (B : Form W) (hB : ∀ x, B x x = 0) (x y : W) :
    B x y = B y x := by
  have h := hB (x+y)
  have hs (a b : Bit) : a+b=0 → a=b := by revert a b; decide
  apply hs
  change (B x) y + (B y) x = 0
  simpa only [map_add,AddMonoidHom.add_apply,hB,zero_add,add_zero,add_comm] using h

theorem same_index_eq (A B : AddSubgroup W) (hle : A ≤ B) (hi : A.index = B.index) :
    A = B := by
  have h1 := A.card_mul_index
  have h2 := B.card_mul_index
  rw [← hi] at h2
  have hp : A.index ≠ 0 := AddSubgroup.index_ne_zero_of_finite
  apply AddSubgroup.eq_of_le_of_card_ge hle
  exact (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hp) (h2.trans h1.symm)).le

private def eval2 (l m : W →+ Bit) : W →+ (Bit × Bit) :=
  { toFun := fun x => (l x,m x), map_zero' := by simp, map_add' := by simp }

omit [Fintype W] in
private theorem two_bit_surj (l m : W →+ Bit) (u v : W)
    (hlu : l u = 1) (hmu : m u = 0) (hlv : l v = 0) (hmv : m v = 1) :
    Function.Surjective (eval2 l m) := by
  have h (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  rintro ⟨i,j⟩
  rcases h i with hi | hi <;> rcases h j with hj | hj <;> subst i <;> subst j
  · exact ⟨0,map_zero _⟩
  · exact ⟨v,Prod.ext hlv hmv⟩
  · exact ⟨u,Prod.ext hlu hmu⟩
  · exact ⟨u+v,Prod.ext (by simp [eval2,map_add,hlu,hlv]) (by simp [eval2,map_add,hmu,hmv])⟩

/-- A polar of radical index four is a single wedge. The two linear
coordinates are exhibited by evaluating the polar at one pair. -/
theorem wedge (B : Form W) (hB : ∀ x, B x x = 0) (hi : B.ker.index = 4) :
    ∃ u v : W,
      (∀ x y, B x y = B v x * B u y + B u x * B v y) ∧
      B v u = 1 ∧ B u v = 1 := by
  have hne : ∃ u v, B u v ≠ 0 := by
    by_contra! h
    have he : B.ker = ⊤ := by ext x; simp [AddMonoidHom.mem_ker,AddMonoidHom.ext_iff,h]
    rw [he,AddSubgroup.index_top] at hi
    contradiction
  obtain ⟨u,v,hn⟩ := hne
  have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  have huv : B u v = 1 := (hb _).resolve_left hn
  have hvu : B v u = 1 := (symmetry B hB _ _).trans huv
  let D := eval2 (B v) (B u)
  have hs : Function.Surjective D := two_bit_surj _ _ u v hvu (hB u) (hB v) huv
  have hD : D.ker.index = 4 := by
    rw [AddSubgroup.index_ker D,AddMonoidHom.range_eq_top.mpr hs,
      AddSubgroup.card_top,Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]
  have he : B.ker = D.ker := by
    apply same_index_eq _ _ _ (hi.trans hD.symm)
    intro x hx
    have hx' : B x = 0 := hx
    have hx (t : W) : B t x = 0 := by rw [symmetry B hB t x,hx',AddMonoidHom.zero_apply]
    change (B v x,B u x) = (0,0)
    rw [hx,hx]
  have formula (x y c : W) (hc : D c = D x) : B x y = B c y := by
    have hz : x-c ∈ D.ker := by
      change D (x-c) = 0
      rw [map_sub,hc,sub_self]
    rw [← he] at hz
    have H : B (x-c) y = 0 := by
      rw [show B (x-c) = 0 from hz,AddMonoidHom.zero_apply]
    rw [map_sub,AddMonoidHom.sub_apply,sub_eq_zero] at H
    exact H
  refine ⟨u,v,fun x y => ?_,hvu,huv⟩
  rcases hb (B v x) with h1 | h1 <;> rcases hb (B u x) with h2 | h2 <;>
    rw [h1,h2]
  · rw [formula x y 0 (by change (B v 0,B u 0) = (B v x,B u x); simp [h1,h2])]
    simp
  · rw [formula x y v (by change (B v v,B u v) = (B v x,B u x); rw [hB,huv,h1,h2])]
    simp
  · rw [formula x y u (by change (B v u,B u u) = (B v x,B u x); rw [hB,hvu,h1,h2])]
    simp
  · rw [formula x y (u+v) (by
      change (B v (u+v),B u (u+v)) = (B v x,B u x)
      simp [map_add,hB,huv,hvu,h1,h2])]
    simp [map_add,AddMonoidHom.add_apply]

omit [Fintype W] in
theorem range_annihilates (B : Form W) (hB : ∀ x, B x x = 0)
    (l : W →+ Bit) (hl : l ∈ B.range) (x : W) (hx : x ∈ B.ker) :
    l x = 0 := by
  obtain ⟨y,rfl⟩ := hl
  rw [symmetry B hB y x,show B x = 0 from hx,AddMonoidHom.zero_apply]

omit [Fintype W] in
private theorem char_nonzero (l : W →+ Bit) (hl : l ≠ 0) : ∃ x, l x = 1 := by
  by_contra! h
  apply hl
  ext x
  have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  exact (hb _).resolve_right (h x)

omit [Fintype W] in
private theorem annihilator_linear (l m K : W →+ Bit) (u v : W)
    (hlu : l u = 1) (hmu : m u = 0) (hlv : l v = 0) (hmv : m v = 1)
    (hk : ∀ x, l x = 0 → m x = 0 → K x = 0) (x : W) :
    K x = l x * K u + m x * K v := by
  have h (c : W) (hl : l c = l x) (hm : m c = m x) : K x = K c := by
    have H := hk (x-c) (by rw [map_sub,hl,sub_self]) (by rw [map_sub,hm,sub_self])
    rwa [map_sub,sub_eq_zero] at H
  have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  rcases hb (l x) with h1 | h1 <;> rcases hb (m x) with h2 | h2 <;> rw [h1,h2]
  · simp [hk x h1 h2]
  · simp [h v (hlv.trans h1.symm) (hmv.trans h2.symm)]
  · simp [h u (hlu.trans h1.symm) (hmu.trans h2.symm)]
  · have hh := h (u+v) (by simp [hlu,hlv,h1]) (by simp [hmu,hmv,h2])
    simp [hh,map_add]

theorem annihilator_eq_range (B : Form W) (hB : ∀ x, B x x = 0)
    (hi : B.ker.index = 4) (K : W →+ Bit) (hK : ∀ x ∈ B.ker, K x = 0) :
    K ∈ B.range := by
  obtain ⟨u,v,hw,hvu,huv⟩ := wedge B hB hi
  have k (x : W) (hl : B v x = 0) (hm : B u x = 0) : K x = 0 := by
    apply hK
    change B x = 0
    ext y
    rw [hw,hl,hm]
    simp
  have hf := annihilator_linear (B v) (B u) K u v hvu (hB u) (hB v) huv k
  have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  rcases hb (K u) with h1 | h1 <;> rcases hb (K v) with h2 | h2
  · refine ⟨0,?_⟩
    ext x
    rw [map_zero,AddMonoidHom.zero_apply,hf,h1,h2,mul_zero,mul_zero,add_zero]
  · refine ⟨u,?_⟩
    ext x
    rw [hf,h1,h2,mul_zero,mul_one,zero_add]
  · refine ⟨v,?_⟩
    ext x
    rw [hf,h1,h2,mul_one,mul_zero,add_zero]
  · refine ⟨u+v,?_⟩
    ext x
    rw [hf,h1,h2,mul_one,mul_one,map_add,AddMonoidHom.add_apply,add_comm]

theorem equal_of_ker (B C : Form W)
    (hB : ∀ x, B x x = 0) (hC : ∀ x, C x x = 0)
    (hi : B.ker.index = 4) (hj : C.ker.index = 4) (he : B.ker = C.ker) :
    B = C := by
  obtain ⟨u,v,hw,hvu,huv⟩ := wedge B hB hi
  have hc (x y : W) : C x y = B v x * C u y + B u x * C v y := by
    apply annihilator_linear (B v) (B u) (C.flip y) u v hvu (hB u) (hB v) huv
    intro t ht ht'
    have hb : t ∈ B.ker := by
      change B t = 0
      ext z
      rw [hw,ht,ht']
      simp
    rw [he] at hb
    change C t y = 0
    rw [show C t = 0 from hb,AddMonoidHom.zero_apply]
  have huv' : C u v = 1 := by
    have h (b : Bit) : b=0 ∨ b=1 := by revert b; decide
    rcases h (C u v) with h' | h'
    · have hvu' := (symmetry C hC v u).trans h'
      have hzero : C = 0 := by
        ext x y
        rw [hc x y,symmetry C hC u y,hc y u,symmetry C hC v y,hc y v,hC,hC,h',hvu']
        simp
      have ht : C.ker = ⊤ := by rw [hzero]; ext; simp [AddMonoidHom.mem_ker]
      rw [ht,AddSubgroup.index_top] at hj
      contradiction
    · exact h'
  have hvu' := (symmetry C hC v u).trans huv'
  ext x y
  rw [hw x y,hc x y,symmetry C hC u y,hc y u,symmetry C hC v y,hc y v,hC,hC,huv',hvu']
  simp

omit [Fintype W] in
private theorem char_pair_surj (l m : W →+ Bit) (hl : l ≠ 0) (hm : m ≠ 0)
    (hne : l ≠ m) : Function.Surjective (eval2 l m) := by
  obtain ⟨u,hu⟩ := char_nonzero l hl
  have hv : ∃ v, l v = 0 ∧ m v = 1 := by
    by_contra! h
    have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
    have hk (x : W) (hx : l x = 0) : m x = 0 := (hb _).resolve_right (h x hx)
    have H (x : W) : m x = l x * m u := by
      rcases hb (l x) with he | he
      · simp [he,hk x he]
      · have h := hk (x-u) (by rw [map_sub,hu,he,sub_self])
        rw [map_sub,sub_eq_zero] at h
        simpa only [he,one_mul] using h
    rcases hb (m u) with hf | hf
    · apply hm
      ext x
      rw [H x,hf,mul_zero]
      rfl
    · apply hne
      ext x
      exact ((H x).trans (by rw [hf,mul_one])).symm
  obtain ⟨v,hlv,hmv⟩ := hv
  have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  rcases hb (m u) with hz | hz
  · exact two_bit_surj l m u v hu hz hlv hmv
  · exact two_bit_surj l m (u-v) v (by rw [map_sub,hu,hlv,sub_zero])
      (by rw [map_sub,hz,hmv,sub_self]) hlv hmv

/-- Three alternating rank-two forms B,C,B+C have a shared nonzero
functional on their radicals. No basis or table of polars is needed. -/
theorem common (B C : Form W) (hB : ∀ x, B x x = 0) (hC : ∀ x, C x x = 0)
    (hi : B.ker.index = 4) (hj : C.ker.index = 4) (hk : (B+C).ker.index = 4) :
    ∃ l : W →+ Bit, l ≠ 0 ∧
      (∀ x ∈ B.ker, l x = 0) ∧ (∀ x ∈ C.ker, l x = 0) ∧
      (∀ x ∈ (B+C).ker, l x = 0) := by
  have hent : B ≠ C := by
    intro h
    have he : B+C = 0 := by
      ext x y
      change B x y + C x y = 0
      rw [h]
      have h2 (b : Bit) : b+b=0 := by revert b; decide
      exact h2 _
    have hs : (B+C).ker = ⊤ := by rw [he]; ext; simp [AddMonoidHom.mem_ker]
    rw [hs,AddSubgroup.index_top] at hk
    contradiction
  have hd (x : W) (hx : x ∈ (B+C).ker) : B x = C x := by
    have H : B x + C x = 0 := hx
    ext y
    have hh := congrArg (fun k : W →+ Bit => k y) H
    change B x y + C x y = 0 at hh
    have he (a b : Bit) : a+b=0 → a=b := by revert a b; decide
    exact he _ _ hh
  have hc : ∃ l : W →+ Bit, l ∈ B.range ∧ l ∈ C.range ∧ l ≠ 0 := by
    by_contra! h
    have h1 : (B+C).ker ≤ B.ker := by
      intro x hx
      change B x = 0
      exact h _ ⟨x,rfl⟩ ⟨x,(hd x hx).symm⟩
    have h2 : (B+C).ker ≤ C.ker := by
      intro x hx
      rw [AddMonoidHom.mem_ker,← hd x hx]
      exact h1 hx
    have he := (same_index_eq _ _ h1 (hk.trans hi.symm)).symm.trans
      (same_index_eq _ _ h2 (hk.trans hj.symm))
    exact hent (equal_of_ker B C hB hC hi hj he)
  obtain ⟨l,hlB,hlC,hl⟩ := hc
  refine ⟨l,hl,range_annihilates B hB l hlB,range_annihilates C hC l hlC,?_⟩
  intro x hx
  by_cases ht : B x = 0
  · exact range_annihilates B hB l hlB x ht
  · by_cases he : l = B x
    · simpa only [he] using hB x
    · exfalso
      let D := eval2 l (B x)
      have hs : Function.Surjective D := char_pair_surj l (B x) hl ht he
      have hD : D.ker.index = 4 := by
        rw [AddSubgroup.index_ker D,AddMonoidHom.range_eq_top.mpr hs,
          AddSubgroup.card_top,Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card]
      have hsB : B.ker ≤ D.ker := fun y hy => Prod.ext
        (range_annihilates B hB l hlB y hy) (range_annihilates B hB (B x) ⟨x,rfl⟩ y hy)
      have hsC : C.ker ≤ D.ker := fun y hy => Prod.ext
        (range_annihilates C hC l hlC y hy)
        (range_annihilates C hC (B x) ⟨x,(hd x hx).symm⟩ y hy)
      exact hent (equal_of_ker B C hB hC hi hj
        ((same_index_eq _ _ hsB (hi.trans hD.symm)).trans
          (same_index_eq _ _ hsC (hj.trans hD.symm)).symm))

#print axioms wedge
#print axioms equal_of_ker
#print axioms common
end Zaremsky.RankTwoPolar
