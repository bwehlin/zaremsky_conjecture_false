import ZaremskyProfileSound

namespace Zaremsky.ProfileBlocks
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatProfile Zaremsky.FlatTypeCounts Zaremsky.FlatExtras
open Zaremsky.TernaryModel Zaremsky.TernaryRankBridge Zaremsky.ProfileSound
open Zaremsky.TernaryBlocks (Off size)
open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]
variable {M : Model G R} {mode : Mode} {mu : D→Nat}

theorem flip (a d : D) : (a⊕₄d)⊕₄d=a := by rw [xor_assoc,FlatProfile.xor_self,xor_zero]
theorem xor_left (a b : D) : a⊕₄b=0 ↔ a=b := by
  constructor
  · intro h
    have H := congrArg (·⊕₄b) h
    change (a⊕₄b)⊕₄b=0⊕₄b at H
    rwa [flip,xor_comm 0,xor_zero] at H
  · intro h
    rw [h,FlatProfile.xor_self]

private theorem ordinary_mem (L : Link M mode mu) {d a : D} (ha : a∈parts mu d) :
    L.e a∈ordinary M.v (L.e d) ∧ L.e (a⊕₄d)∈ordinary M.v (L.e d) := by
  obtain ⟨ha0,hab,had,hpa,hpb⟩ := (Finset.mem_filter.mp ha).2
  have h0 : a≠0 := ne_of_gt ha0
  have h1 : a⊕₄d≠0 := fun e=>had ((xor_left _ _).mp e)
  have hA := (occupied_mem M.v (L.e a)).mpr ⟨ne L h0,present L hpa⟩
  have hB := (occupied_mem M.v (L.e (a⊕₄d))).mpr ⟨ne L h1,present L hpb⟩
  constructor
  · exact Finset.mem_filter.mpr ⟨hA,by rwa [←L.add]⟩
  · exact Finset.mem_filter.mpr ⟨hB,by rwa [←L.add,flip]⟩

private theorem no_flip {d a b : D} {mu : D→Nat}
    (ha : a∈parts mu d) (hb : b∈parts mu d) : a≠b⊕₄d := by
  intro e
  have h1 := (Finset.mem_filter.mp ha).2.2.1
  have h2 := (Finset.mem_filter.mp hb).2.2.1
  rw [e,flip] at h1
  exact (lt_asymm h1 h2)

theorem parts_le (L : Link M mode mu) (d : D) :
    2*(parts mu d).card≤(ordinary M.v (L.e d)).card := by
  classical
  let A := (parts mu d).image L.e
  let B := (parts mu d).image (fun a=>L.e (a⊕₄d))
  have hA : A.card=(parts mu d).card := Finset.card_image_of_injective _ L.e.injective
  have hB : B.card=(parts mu d).card :=
    Finset.card_image_of_injective _ (fun a b h=>by
      have he := congrArg (·⊕₄d) (L.e.injective h)
      simpa only [flip] using he)
  have hD : Disjoint A B := Finset.disjoint_left.mpr (by
    intro a ha hb
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp hb
    exact no_flip hu hv (L.e.injective (he.trans hf.symm)))
  have hS : A∪B⊆ordinary M.v (L.e d) := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      exact (ordinary_mem L hu).1
    · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
      exact (ordinary_mem L hu).2
  have H := Finset.card_le_card hS
  rw [Finset.card_union_of_disjoint hD,hA,hB] at H
  omega

theorem recovery_upper (L : Link M mode mu) (d : D) (hd : d≠0) (hm : 0<mu d) :
    (parts mu d).card+zeroExtra mu d≤6 := by
  classical
  obtain ⟨i,hi⟩ := present L hm
  have h0 : M.v i≠0 := hi ▸ ne L hd
  have H := endpoints M.v i h0
  rw [hi] at H
  have HA := parts_le L d
  have hC := (M.recover i h0).2
  have he : extraBit M.v (L.e d)=zeroExtra mu d := by
    have hh : extra M.v (L.e d) ↔ 0<mu 0 ∧ 2≤mu d := by
      unfold extra
      rw [←L.zero,←multiplicity_positive,←multiplicity_repeated,L.count,L.count]
    by_cases h : extra M.v (L.e d)
    · simp only [extraBit,zeroExtra,ite_eq_left h,ite_eq_left (hh.mp h)]
    · simp only [extraBit,zeroExtra,ite_eq_right h,ite_eq_right (fun h'=>h (hh.mpr h'))]
  rw [he] at H
  omega

theorem count_bound (L : Link M mode mu) (d : D) (hd : d≠0) (hm : 0<mu d) :
    (singular mu d).card ≤ 2+2*Module.finrank T ↥(fullKer M) := by
  classical
  let K := {a // a∈singular mu d}
  obtain ⟨i,hi⟩ := present L hm
  have hne : M.v i≠0 := hi ▸ ne L hd
  let a (k : K) := L.e k.val
  have kpart (k : K) : k.val∈parts mu d := (Finset.mem_filter.mp k.property).1
  have hInj : Function.Injective a := fun x y h=>Subtype.ext (L.e.injective h)
  have hDis (k l : K) : a k≠a l+M.v i := by
    rw [hi,←L.add]
    exact fun h=>no_flip (kpart k) (kpart l) (L.e.injective h)
  have ha (k : K) : a k≠M.v i := fun h=>(Finset.mem_filter.mp (kpart k)).2.2.2.1
    (L.e.injective (h.trans hi))
  have hb (k : K) : L.e (k.val⊕₄d)≠M.v i := by
    intro h
    have he := congrArg (·⊕₄d) (L.e.injective (h.trans hi))
    change (k.val⊕₄d)⊕₄d=d⊕₄d at he
    rw [flip,FlatProfile.xor_self] at he
    exact (ne_of_gt (Finset.mem_filter.mp (kpart k)).2.1) he
  have hAt (k : K) : ∃ j : Off i,M.v j.val=a k := by
    obtain ⟨j,hj⟩ := present L (Finset.mem_filter.mp (kpart k)).2.2.2.2.1
    exact ⟨⟨j,fun h=>ha k (hj.symm.trans (congrArg M.v h))⟩,hj⟩
  have hS (k : K) : (size M i (a k):T)*(size M i (a k+M.v i):T)=1 := by
    have H := (Finset.mem_filter.mp k.property).2
    rw [hi,←L.add,size_eq M i _ (ha k),size_eq M i _ (hb k),L.count,L.count,←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ 1 3).mpr H
  have H := singular_bound M i hne a hInj hDis hAt hS
  rwa [Fintype.card_coe] at H

#print axioms recovery_upper
#print axioms count_bound
end Zaremsky.ProfileBlocks
