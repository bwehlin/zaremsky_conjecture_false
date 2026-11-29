import ZaremskyFlatCoordinates

namespace Zaremsky.FlatProfile
open Zaremsky.AffineBaseline Zaremsky.VolumeForms Zaremsky.FlatCoordinates
open scoped BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev D := Fin 16

/-- Finite indices for the sixteen binary labels, without a machine integer. -/
def xor (a b : D) : D := Fin.ofNat 16 (a.val ^^^ b.val)
infixl:65 " ⊕₄ " => xor

def bits (x : D) : Cube 4 := fun k=>if x.val.testBit k.val then 1 else 0

private theorem bits_bijective : Function.Bijective bits := by
  classical
  have hi : ∀ x y : D,(∀ k : Fin 4,bits x k=bits y k)→x=y := by decide
  have hC : Fintype.card (Cube 4)=Fintype.card D := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,Fintype.card_fin]
    decide
  have hinj : Function.Injective bits := fun x y he=>hi x y (congrFun he)
  exact ⟨hinj,(Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj,hC.symm⟩ |>.2⟩

noncomputable def bitsEquiv : D≃Cube 4 := Equiv.ofBijective bits bits_bijective

theorem bits_zero : bits 0=0 := by funext k; exact (by decide : ∀ k : Fin 4,bits 0 k=0) k
theorem bits_xor (x y : D) : bits (x⊕₄y)=bits x+bits y := by
  funext k
  exact (by decide : ∀ x y : D,∀ k : Fin 4,bits (x⊕₄y) k=bits x k+bits y k) x y k
theorem bits_one : bits 1=unit 0 := by funext k; exact (by decide : ∀ k : Fin 4,bits 1 k=unit 0 k) k
theorem bits_two : bits 2=unit 1 := by funext k; exact (by decide : ∀ k : Fin 4,bits 2 k=unit 1 k) k
theorem bits_four : bits 4=unit 2 := by funext k; exact (by decide : ∀ k : Fin 4,bits 4 k=unit 2 k) k
theorem xor_self : ∀ x : D,x⊕₄x=0 := by decide
theorem xor_comm : ∀ x y : D,x⊕₄y=y⊕₄x := by decide
theorem xor_assoc (x y z : D) : (x⊕₄y)⊕₄z=x⊕₄(y⊕₄z) := by
  apply bits_bijective.1; simp only [bits_xor,add_assoc]
theorem xor_zero : ∀ x : D,x⊕₄0=x := by decide

/-- The three cases are a pair, a dependent triple, and an independent
triple of absent types. The extras are a multiset of size two or three. -/
inductive Mode where
  | pair | line | cube
  deriving DecidableEq

def missing : Mode→List D
  | .pair=>[1,2]
  | .line=>[1,2,3]
  | .cube=>[1,2,4]

def extraTypes (mode : Mode) (x y : D) : List D :=
  match mode with
  | .pair=>[x,x⊕₄3]
  | .line=>[x,y,x⊕₄y]
  | .cube=>[x,y,x⊕₄y⊕₄7]

def mult (mode : Mode) (x y d : D) : Nat :=
  (if d=0 ∨ d∈missing mode then 0 else 1)+(extraTypes mode x y).count d

def parts (mu : D→Nat) (d : D) : Finset D :=
  Finset.univ.filter (fun a=>0<a ∧ a<a⊕₄d ∧ a≠d ∧ 0<mu a ∧ 0<mu (a⊕₄d))

def singular (mu : D→Nat) (d : D) : Finset D :=
  (parts mu d).filter (fun a=>(mu a*mu (a⊕₄d))%3=1)

def zeroExtra (mu : D→Nat) (d : D) : Nat :=
  if 0<mu 0 ∧ 2≤mu d then 1 else 0

def valid (mode : Mode) (x y : D) : Prop :=
  ((extraTypes mode x y).all (fun x=>!(missing mode).contains x))=true ∧
  (mode=.pair → ∀ d : D,d≠0 → 0<mult mode x y d →
      (parts (mult mode x y) d).card+zeroExtra (mult mode x y) d≤6)

instance validDec (mode : Mode) (x y : D) : Decidable (valid mode x y) := by unfold valid; infer_instance

/-- Closure under phase-independent vanishing rules. An already zero,
absent, or seeded type contributes no coefficient. Only the 16 type
labels are examined; neither columns nor phases are enumerated. -/
def step (mode : Mode) (mu : D→Nat) (Z : Finset D) : Finset D :=
  Finset.univ.filter fun x =>
    x∈Z ∨
    (x=0 ∧ ∃ y : D,y≠0 ∧ mu y=1 ∧ (missing mode).any (fun t=>decide (y⊕₄t≠0 ∧ mu (y⊕₄t)=1))) ∨
    (x≠0 ∧ (missing mode).any (fun t=>decide (0<mu (x⊕₄t) ∧ (x⊕₄t)∈Z))) ∨
    (x≠0 ∧ 2≤mu x ∧ (0:D)∈Z ∧ (missing mode).any (fun t=>decide (0<mu (x⊕₄t)))) ∨
    (x≠0 ∧ ∃ y : D,y≠x ∧ 0<mu y ∧ y∈Z ∧ (x⊕₄y)∈Z) ∨
    (x≠0 ∧ mu x=1 ∧ ∃ y : D,0<mu y ∧ y∈Z ∧ 0<mu (x⊕₄y) ∧ (x⊕₄y)∈Z) ∨
    (x≠0 ∧ (missing mode).any (fun t=>decide (0<mu (x⊕₄t)) &&
      (missing mode).any (fun s=>
        let y := (x⊕₄t)⊕₄s
        decide (y≠x ∧ 0<mu y ∧ (x⊕₄y)∈Z))))

def closure (mode : Mode) (mu : D→Nat) (seed : Finset D) : Finset D :=
  let K := (Finset.univ.filter (fun d=>mu d=0)) ∪ seed
  let B := step mode mu K
  let C := step mode mu B
  let E := step mode mu C
  step mode mu E

def verified (mode : Mode) (x y : D) : Prop :=
  let mu := mult mode x y
  (∃ d : D,d≠0 ∧ 0<mu d ∧ (if mode=.pair then 6 else 3)≤(singular mu d).card) ∧
  (if mode=.pair then ∃ z : D,mu z=1 ∧ closure mode mu {z}=Finset.univ
   else ∀ d : D,d≠0 → d∈closure mode mu ∅)

instance verifiedDec (mode : Mode) (x y : D) : Decidable (verified mode x y) := by unfold verified; infer_instance

end Zaremsky.FlatProfile
