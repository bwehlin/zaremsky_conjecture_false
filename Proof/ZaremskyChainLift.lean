import ZaremskyChainCarrier

namespace Zaremsky.Simplicial.FiniteSupport
variable {V W : Type} {K : Complex V} {L : Complex W}

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T

def augment (K : Complex V) (L : Complex W) : Chain K 0 →+ Chain L 0 :=
  extend (fun _ => basis (faceZero L))

theorem augment_single (a : K.Face 0) (c : Bit) :
    augment K L (Finsupp.single a c) = Finsupp.single (faceZero L) c := by
  rw [augment,extend_single]
  simp [basis,Finsupp.smul_single,smul_eq_mul]

theorem push_augment (g : Map K L) : push g 0 = augment K L := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  ext b
  have ha := Finset.card_eq_zero.mp a.property.2
  rw [push_single,augment_single]
  simp [ha,Subsingleton.elim (faceZero L) b,Finset.card_eq_zero.mp b.property.2]

structure LiftStage (C : Carrier K L) (n : Nat) where
  app : Chain K n →+ Chain L n
  supports : ∀ (a : K.Face n) (c : Bit), Supported (C.obj a.val) (app (Finsupp.single a c))
  cycle : ∀ x, Cycle x → Cycle (app x)

private def firstStage (C : Carrier K L) : LiftStage C 0 :=
  ⟨augment K L, fun a c => by
    rw [augment_single]
    exact supported_single _ _ (Finset.empty_subset _), fun _ _ => trivial⟩

private theorem next_exists (C : Carrier K L) (n : Nat) (prev : LiftStage C n)
    (a : K.Face (n+1)) : ∃ y : Chain L (n+1),
      Supported (C.obj a.val) y ∧ d L n y = prev.app (d K n (basis a)) := by
  apply C.fill a.val a.property.1 (Finset.card_pos.mp (by rw [a.property.2]; omega))
  · rw [basis,d_single,map_sum]
    apply supported_sum
    intro b _
    exact supported_mono (prev.supports (erase a b) 1)
      (C.mono a.property.1 (Finset.erase_subset _ _))
  · apply prev.cycle
    cases n with
    | zero => trivial
    | succ n =>
      change d K n (d K (n+1) (basis a)) = 0
      exact dd_apply n _

private def nextApp (C : Carrier K L) (n : Nat) (prev : LiftStage C n) :
    Chain K (n+1) →+ Chain L (n+1) :=
  extend (fun a => (next_exists C n prev a).choose)

private theorem next_comm (C : Carrier K L) (n : Nat) (prev : LiftStage C n) :
    (d L n).comp (nextApp C n prev) = prev.app.comp (d K n) := by
  apply Finsupp.addHom_ext
  intro a c
  have Hc : ∀ t : Bit, t=0 ∨ t=1 := by decide
  obtain (hc | hc) := Hc c
  · simp [hc]
  · simp only [hc,AddMonoidHom.comp_apply,nextApp,extend_single,one_smul]
    exact (next_exists C n prev a).choose_spec.2

private def nextStage (C : Carrier K L) (n : Nat) (prev : LiftStage C n) : LiftStage C (n+1) where
  app := nextApp C n prev
  supports a c := by
    rw [nextApp,extend_single]
    intro b hb
    exact (next_exists C n prev a).choose_spec.1 b
      (fun he => hb (by simp [Finsupp.smul_apply,he]))
  cycle x hx := by
    change d K n x = 0 at hx
    change d L n (nextApp C n prev x) = 0
    have hh := DFunLike.congr_fun (next_comm C n prev) x
    change d L n (nextApp C n prev x) = prev.app (d K n x) at hh
    rw [hh,hx,map_zero]

private def liftStage (C : Carrier K L) : (n : Nat) → LiftStage C n
  | 0 => firstStage C
  | n+1 => nextStage C n (liftStage C n)

/-- Construct an augmentation-preserving chain map by filling boundaries locally. -/
def chainLift (C : Carrier K L) : ChainMap K L :=
  ⟨fun n => (liftStage C n).app, fun n => (next_comm C n (liftStage C n)).symm⟩

theorem chainLift_carried (C : Carrier K L) : Carried C (chainLift C) :=
  fun n => (liftStage C n).supports

theorem chainLift_augment (C : Carrier K L) : (chainLift C).app 0 = augment K L := rfl

theorem ChainMap.chain_cycle (f : ChainMap K L) (x : Chain K n) (hx : Cycle x) :
    Cycle (f.app n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    change d K n x=0 at hx
    change d L n (f.app (n+1) x)=0
    rw [← f.comm_apply,hx,map_zero]

theorem carried_apply (C : Carrier K L) (f : ChainMap K L) (hf : Carried C f)
    {s : Finset V} (hs : K.face s) (x : Chain K n) (hx : Supported s x) :
    Supported (C.obj s) (f.app n x) := by
  rw [← extend_identity (f.app n)]
  apply extend_support
  intro a ha
  exact supported_mono (hf n a 1) (C.mono hs (hx a ha))

def identityMap (K : Complex V) : Map K K :=
  ⟨id, fun s _ hs => by rwa [Finset.image_id]⟩

theorem push_identity (K : Complex V) (n : Nat) : push (identityMap K) n =
    AddMonoidHom.id (Chain K n) := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  ext b
  rw [push_single,AddMonoidHom.id_apply,Finsupp.single_apply]
  change (if a.val.image id = b.val then c else 0) = (if a=b then c else 0)
  simp [Subtype.ext_iff]

#print axioms chainLift
end
end Zaremsky.Simplicial.FiniteSupport
