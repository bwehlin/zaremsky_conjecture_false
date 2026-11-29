import ZaremskyCubicLeading

namespace Zaremsky.CubicContractions
open Zaremsky.AffineBaseline Zaremsky.CubicLeading

abbrev Trip := Bit × Bit × Bit
abbrev Six := Trip × Trip

def cross (u : Trip) : Trip →+ Trip :=
  { toFun := fun v => (u.2.1*v.2.2+u.2.2*v.2.1,
      u.1*v.2.2+u.2.2*v.1,u.1*v.2.1+u.2.1*v.1)
    map_zero' := by simp
    map_add' := by
      rintro ⟨a,b,c⟩ ⟨x,y,z⟩
      apply Prod.ext
      · change u.2.1*(c+z)+u.2.2*(b+y) = (u.2.1*c+u.2.2*b)+(u.2.1*z+u.2.2*y)
        ring
      · apply Prod.ext
        · change u.1*(c+z)+u.2.2*(a+x) = (u.1*c+u.2.2*a)+(u.1*z+u.2.2*x)
          ring
        · change u.1*(b+y)+u.2.1*(a+x) = (u.1*b+u.2.1*a)+(u.1*y+u.2.1*x)
          ring }

def dot (u v : Trip) : Bit := u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

def coords {W : Type*} [AddCommGroup W] (a b c : W →+ Bit) : W →+ Trip :=
  { toFun := fun x => (a x,b x,c x),map_zero' := by simp,map_add' := by simp }

private theorem dot_zero (u : Trip) : (∀ v, dot u v=0) ↔ u=0 := by
  constructor
  · intro h
    have h1 := h (1,0,0)
    have h2 := h (0,1,0)
    have h3 := h (0,0,1)
    simp only [dot,Prod.fst,Prod.snd,mul_zero,mul_one,add_zero,zero_add] at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · rintro rfl v
    change 0*v.1+0*v.2.1+0*v.2.2=0
    simp

theorem volume_cross {W : Type*} [AddCommGroup W] (a b c : W →+ Bit) (x y z : W) :
    volume a b c x y z = dot (cross (coords a b c x) (coords a b c y)) (coords a b c z) := by
  change _ = (b x*c y+c x*b y)*a z+(a x*c y+c x*a y)*b z+(a x*b y+b x*a y)*c z
  unfold volume
  ring

private theorem cross_zero (u v : Trip) :
    cross u v=0 ↔ u=0 ∨ v=0 ∨ v=u := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨x,y,z⟩
  have hb (b : Bit) : b=0 ∨ b=1 := by revert b; decide
  have h (a b : Bit) : a+b=0 ↔ a=b := by revert a b; decide
  have h' (a b : Bit) : a*b+b*a=0 := by revert a b; decide
  constructor
  · intro hz
    change (b*z+c*y,a*z+c*x,a*y+b*x)=((0:Bit),0,0) at hz
    have h1 : b*z+c*y=0 := congrArg Prod.fst hz
    have h2 : a*z+c*x=0 := congrArg (fun x : Trip => x.2.1) hz
    have h3 : a*y+b*x=0 := congrArg (fun x : Trip => x.2.2) hz
    rcases hb a with ha|ha
    · rcases hb b with hb'|hb'
      · rcases hb c with hc|hc
        · left
          exact Prod.ext ha (Prod.ext hb' hc)
        · rw [ha,hc,zero_mul,one_mul,zero_add] at h2
          rw [hb',hc,zero_mul,one_mul,zero_add] at h1
          rcases hb z with h0|h0
          · exact Or.inr (Or.inl (Prod.ext h2 (Prod.ext h1 h0)))
          · exact Or.inr (Or.inr (Prod.ext (h2.trans ha.symm) (Prod.ext (h1.trans hb'.symm) (h0.trans hc.symm))))
      · rw [ha,hb',zero_mul,one_mul,zero_add] at h3
        rw [hb',one_mul,h] at h1
        rcases hb y with h0|h0
        · rw [h0,mul_zero] at h1
          exact Or.inr (Or.inl (Prod.ext h3 (Prod.ext h0 h1)))
        · rw [h0,mul_one] at h1
          exact Or.inr (Or.inr (Prod.ext (h3.trans ha.symm) (Prod.ext (h0.trans hb'.symm) h1)))
    · rw [ha,one_mul,h] at h2 h3
      rcases hb x with h0|h0
      · rw [h0,mul_zero] at h2 h3
        exact Or.inr (Or.inl (Prod.ext h0 (Prod.ext h3 h2)))
      · rw [h0,mul_one] at h2 h3
        exact Or.inr (Or.inr (Prod.ext (h0.trans ha.symm) (Prod.ext h3 h2)))
  · rintro (hu | hv | he)
    · cases hu
      change (0*z+0*y,0*z+0*x,0*y+0*x) = ((0:Bit),0,0)
      simp
    · rw [hv,map_zero]
    · cases he
      change (b*c+c*b,a*c+c*a,a*b+b*a) = ((0:Bit),0,0)
      rw [h',h',h']

private theorem card_trip : Nat.card Trip = 8 := by
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_prod,ZMod.card]

private theorem cross_ker_card (u : Trip) :
    Nat.card (cross u).ker = if u=0 then 8 else 2 := by
  classical
  letI : Fintype (cross u).ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have hh (v : Trip) : v ∈ (cross u).ker ↔ u=0 ∨ v=0 ∨ v=u := cross_zero u v
  by_cases h : u=0
  · have H : (Finset.univ.filter (fun v => v ∈ (cross u).ker)) = Finset.univ := by
      ext v
      rw [Finset.mem_filter,hh]
      simp only [Finset.mem_univ,true_and,h,true_or,false_or]
    rw [if_pos h,H,Finset.card_univ,← Nat.card_eq_fintype_card,card_trip]
  · have H : (Finset.univ.filter (fun v => v ∈ (cross u).ker)) = {0,u} := by
      ext v
      rw [Finset.mem_filter,hh]
      simp only [Finset.mem_univ,true_and,h,true_or,false_or,Finset.mem_insert,Finset.mem_singleton]
    rw [if_neg h,H,Finset.card_pair (Ne.symm h)]

variable {W : Type*} [AddCommGroup W]

/-- The contraction radical of two disjoint determinant forms is a
pair of cross-product kernels. Its index distinguishes the two original
factor spaces from their complement. -/
theorem contraction_index (F G : W →+ Trip)
    (hs : Function.Surjective (F.prod G)) (x : W) :
    ∃ R : AddSubgroup W,
      (∀ y, y∈R ↔ ∀ z, dot (cross (F x) (F y)) (F z) +
          dot (cross (G x) (G y)) (G z)=0) ∧
      R.index = if F x=0 ∧ G x=0 then 1
        else if F x=0 ∨ G x=0 then 4 else 16 := by
  classical
  let C : Six →+ Six := AddMonoidHom.prodMap (cross (F x)) (cross (G x))
  let H := C.comp (F.prod G)
  refine ⟨H.ker,?_,?_⟩
  · intro y
    change ((cross (F x) (F y)),(cross (G x) (G y))) = (0,0) ↔ _
    constructor
    · intro h z
      rw [show cross (F x) (F y) = 0 from congrArg Prod.fst h,
        show cross (G x) (G y) = 0 from congrArg Prod.snd h]
      change (0*(F z).1+0*(F z).2.1+0*(F z).2.2)+(0*(G z).1+0*(G z).2.1+0*(G z).2.2)=0
      simp
    · intro h
      apply Prod.ext
      · apply (dot_zero _).mp
        intro z
        obtain ⟨w,hw⟩ := hs (z,0)
        have hF : F w=z := congrArg Prod.fst hw
        have hG : G w=0 := congrArg Prod.snd hw
        simpa [hF,hG,dot] using h w
      · apply (dot_zero _).mp
        intro z
        obtain ⟨w,hw⟩ := hs (0,z)
        have hF : F w=0 := congrArg Prod.fst hw
        have hG : G w=z := congrArg Prod.snd hw
        simpa [hF,hG,dot] using h w
  · have hr : H.range = C.range := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨(F.prod G) w,rfl⟩
      · rintro ⟨w,rfl⟩
        obtain ⟨v,hv⟩ := hs w
        exact ⟨v,congrArg C hv⟩
    rw [AddSubgroup.index_ker H,hr,← AddSubgroup.index_ker C]
    have h := C.ker.card_mul_index
    have hc : Nat.card Six = 64 := by rw [Nat.card_prod,card_trip]
    have hcart : Nat.card C.ker = Nat.card (cross (F x)).ker * Nat.card (cross (G x)).ker := by
      unfold C
      rw [AddMonoidHom.ker_prodMap]
      exact (Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv).trans (Nat.card_prod _ _)
    rw [hc,hcart,cross_ker_card,cross_ker_card] at h
    by_cases hf : F x=0 <;> by_cases hg : G x=0 <;> simp only [hf,hg,if_true,if_false,true_and,false_and,true_or,false_or,or_true,or_false] at h ⊢ <;> omega

theorem single_contraction_index (F : W →+ Trip) (hs : Function.Surjective F) (x : W) :
    ∃ R : AddSubgroup W,
      (∀ y, y∈R ↔ ∀ z, dot (cross (F x) (F y)) (F z)=0) ∧ R.index≤4 := by
  classical
  let C := cross (F x)
  let H := C.comp F
  refine ⟨H.ker,?_,?_⟩
  · intro y
    change cross (F x) (F y)=0 ↔ _
    constructor
    · intro h z
      exact (dot_zero _).mpr h (F z)
    · intro h
      apply (dot_zero _).mp
      intro z
      obtain ⟨w,rfl⟩ := hs z
      exact h w
  · have hr : H.range=C.range := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩
        exact ⟨F w,rfl⟩
      · rintro ⟨w,rfl⟩
        obtain ⟨v,hv⟩ := hs w
        exact ⟨v,congrArg C hv⟩
    rw [AddSubgroup.index_ker H,hr,← AddSubgroup.index_ker C]
    have h := C.ker.card_mul_index
    have hc : Nat.card C.ker = if F x=0 then 8 else 2 := cross_ker_card _
    rw [hc,card_trip] at h
    by_cases he : F x=0 <;> simp only [he,if_true,if_false] at h <;> omega

#print axioms contraction_index
#print axioms single_contraction_index
end Zaremsky.CubicContractions
