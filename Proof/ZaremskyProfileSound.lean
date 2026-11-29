import ZaremskyFlatProfile
import ZaremskyFlatExtras
import ZaremskyFlatPropagation
import ZaremskyTernarySupport

namespace Zaremsky.ProfileSound
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatProfile Zaremsky.FlatTypeCounts Zaremsky.FlatExtras
open Zaremsky.TernaryModel Zaremsky.TernaryRankBridge Zaremsky.FlatPropagation
open scoped BigOperators

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

/-- A pure type profile coupled to the exact actual sign model. -/
structure Link (M : Model G R) (mode : Mode) (mu : D→Nat) where
  e : D≃G
  zero : e 0=0
  add : ∀ a b,e (a⊕₄b)=e a+e b
  miss : ∀ a,a∈missing mode ↔ e a∈missed M.v
  count : ∀ a,multiplicity M.v (e a)=mu a

variable {M : Model G R} {mode : Mode} {mu : D→Nat}

theorem ne (L : Link M mode mu) {a : D} (h : a≠0) : L.e a≠0 :=
  fun H=>h (L.e.injective (H.trans L.zero.symm))

theorem present (L : Link M mode mu) {a : D} (h : 0<mu a) : ∃ i,M.v i=L.e a :=
  (multiplicity_positive _ _).mp (by rwa [L.count])

theorem one (L : Link M mode mu) {a : D} (h : mu a=1) :
    ∃ i,M.v i=L.e a ∧ (∀ j,M.v j=L.e a→j=i) :=
  (multiplicity_one _ _).mp (by rwa [L.count])

theorem repeat_at (L : Link M mode mu) {a : D} (h : 2≤mu a) :
    ∃ i j,i≠j ∧ M.v i=L.e a ∧ M.v j=L.e a :=
  (multiplicity_repeated _ _).mp (by rwa [L.count])

/-- Pull back a missing-class edge to two actual slots. -/
theorem missing_target (L : Link M mode mu) {a t : D} (ht : t∈missing mode) :
    L.e a+L.e (a⊕₄t)∈missed M.v := by
  rw [←L.add,←xor_assoc,FlatProfile.xor_self,xor_comm 0 t,xor_zero]
  exact (L.miss t).mp ht

private theorem same_neighbor (L : Link M mode mu) (l : fullKer M)
    {a t s : D} (ht : t∈missing mode) (hs : s∈missing mode)
    (hn : 0<mu (a⊕₄t)) (hb : 0<mu ((a⊕₄t)⊕₄s))
    (hab : ((a⊕₄t)⊕₄s)≠a)
    (hZ : Killed M l (L.e (a⊕₄((a⊕₄t)⊕₄s)))) :
    Killed M l (L.e a) := by
  obtain ⟨n,hn'⟩ := present L hn
  obtain ⟨j,hj⟩ := present L hb
  intro i hi
  have h1 := missing_edge M l (i:=i) (j:=n) (by rw [hi,hn']; exact missing_target L ht)
  have h2 := missing_edge M l (i:=n) (j:=j) (by rw [hn',hj]; exact missing_target L hs)
  have hij : i≠j := fun e=>hab (L.e.injective (hj.symm.trans ((congrArg M.v e).symm.trans hi)))
  have h3 := kernel_eqs M l i j hij
  have hh := type_sum_zero M l hZ
  rw [L.add,←hi,←hj] at hh
  rw [hh,mul_zero,add_zero] at h3
  calc
    l.val i = 4*l.val i := by rw [show (4:T)=1 by decide,one_mul]
    _ = 2*((l.val i+l.val n)-(l.val n+l.val j)+(l.val i+l.val j)) := by ring
    _ = 0 := by rw [h1,h2,h3]; simp

theorem step_sound (L : Link M mode mu) (l : fullKer M) (Z : Finset D)
    (hZ : ∀ x∈Z,Killed M l (L.e x)) :
    ∀ x∈step mode mu Z,Killed M l (L.e x) := by
  intro a ha
  have h := (Finset.mem_filter.mp ha).2
  simp only [List.any_eq_true,List.mem_map, Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h|h|h|h|h|h|h
  · exact hZ a h
  · obtain ⟨rfl,b,hb,hb1,t,ht,hc,hc1⟩ := h
    obtain ⟨i,hi,hui⟩ := one L hb1
    obtain ⟨j,hj,huj⟩ := one L hc1
    rw [L.zero]
    exact killed_zero_slot M l (hi ▸ ne L hb) (hj ▸ ne L hc)
      (by rw [hi,hj]; exact missing_target L ht)
      (fun k e=>hui k (e.trans hi)) (fun k e=>huj k (e.trans hj))
  · obtain ⟨_,t,ht,hp,hk⟩ := h
    exact spread M l (by rw [add_comm]; exact missing_target L ht) (present L hp) (hZ _ hk)
  · obtain ⟨_,hRep,h0,t,ht,hp⟩ := h
    exact twins M l (missing_target L ht) (present L hp) (L.zero ▸ hZ 0 h0) (repeat_at L hRep)
  · obtain ⟨_,b,hba,hb,hbZ,htZ⟩ := h
    obtain ⟨j,hj⟩ := present L hb
    intro i hi
    have hij : i≠j := fun e=>hba (L.e.injective (hj.symm.trans ((congrArg M.v e).symm.trans hi)))
    exact killed_with_target M l hij (hZ b hbZ j hj) (by rw [hi,hj,←L.add]; exact hZ _ htZ)
  · obtain ⟨hn,h1,b,hb,hbz,hc,hcz⟩ := h
    obtain ⟨j,hj⟩ := present L hb
    obtain ⟨k,hk⟩ := present L hc
    obtain ⟨i,hi,hui⟩ := one L h1
    have H : M.v j+M.v k=M.v i := by
      rw [hj,hk,hi,←L.add,xor_comm a b,←xor_assoc,FlatProfile.xor_self,xor_comm 0,xor_zero]
    have hjk : j≠k := fun e=>ne L hn (by rw [←hi,←H,e,binary_add_self])
    have h := singleton_target M l hjk (hZ _ hbz j hj) (hZ _ hcz k hk) H
      (fun k e=>hui k (e.trans hi))
    intro j hj
    rwa [hui j hj]
  · obtain ⟨_,t,ht,hn,s,hs,hm,hb,hk⟩ := h
    exact same_neighbor L l ht hs hn hb hm (hZ _ hk)

theorem closure_sound (L : Link M mode mu) (l : fullKer M) (S : Finset D)
    (hS : ∀ a∈S,Killed M l (L.e a)) :
    ∀ a∈FlatProfile.closure mode mu S,Killed M l (L.e a) := by
  unfold FlatProfile.closure
  apply step_sound L l
  apply step_sound L l
  apply step_sound L l
  apply step_sound L l
  intro a ha
  rcases Finset.mem_union.mp ha with ha|ha
  · have hz := (Finset.mem_filter.mp ha).2
    intro i hi
    have he : 0<mu a := by
      rw [←L.count]
      exact (multiplicity_positive _ _).mpr ⟨i,hi⟩
    omega
  · exact hS a ha

#print axioms closure_sound
end Zaremsky.ProfileSound
