import ZaremskyFacePush
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Finsupp.Ext

namespace Zaremsky.Simplicial.FiniteSupport
open scoped BigOperators

abbrev Bit := ZMod 2
variable {V W : Type} {K : Complex V} {L : Complex W}

abbrev Chain (K : Complex V) (n : Nat) := K.Face n →₀ Bit

structure Map (K : Complex V) (L : Complex W) where
  toFun : V → W
  face : ∀ (s : Finset V) [DecidableEq W], K.face s → L.face (s.image toFun)

noncomputable section
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T

def basis (a : K.Face n) : Chain K n := Finsupp.single a 1

def extend {X : Type} [AddCommMonoid X] [Module Bit X] (v : K.Face n → X) :
    Chain K n →+ X :=
  Finsupp.liftAddHom (fun a => ⟨⟨fun c => c • v a,zero_smul _ _⟩,fun _ _ => add_smul _ _ _⟩)

theorem extend_single {X : Type} [AddCommMonoid X] [Module Bit X] (v : K.Face n → X)
    (a : K.Face n) (c : Bit) :
    extend v (Finsupp.single a c) = c • v a := by
  exact Finsupp.liftAddHom_apply_single _ _ _

def erase (a : K.Face (n+1)) (x : {x // x ∈ a.val}) : K.Face n :=
  ⟨a.val.erase x.val, K.down a.property.1 (Finset.erase_subset _ _),
    by rw [Finset.card_erase_of_mem x.property,a.property.2]; omega⟩

def d (K : Complex V) (n : Nat) : Chain K (n+1) →+ Chain K n :=
  extend (fun a => ∑ x ∈ a.val.attach, basis (erase a x))

theorem d_single (a : K.Face (n+1)) (c : Bit) :
    d K n (Finsupp.single a c) = ∑ x ∈ a.val.attach, Finsupp.single (erase a x) c := by
  unfold d
  rw [extend_single,Finset.smul_sum]
  simp only [basis,Finsupp.smul_single,smul_eq_mul,mul_one]

private theorem of_erase_eq (a : K.Face (n+1)) (b : K.Face n) (x : {x // x∈a.val}) :
    erase a x = b ↔ a.val.erase x.val = b.val :=
  ⟨congrArg Subtype.val,fun h => by apply Subtype.ext; exact h⟩

theorem d_coeff (a : K.Face (n+1)) (b : K.Face n) (c : Bit) :
    d K n (Finsupp.single a c) b = if b.val ⊆ a.val then c else 0 := by
  classical
  rw [d_single,Finsupp.finsetSum_apply]
  have h := FacePush.incidence id a.val b.val (by rw [a.property.2,b.property.2])
  simp only [Finset.image_id, a.property.2, true_and] at h
  have he : (∑ x ∈ a.val.attach, (if erase a x = b then c else 0 : Bit)) =
      c * (∑ x ∈ a.val, (if a.val.erase x = b.val then 1 else 0 : Bit)) := by
    rw [Finset.mul_sum,← Finset.sum_attach a.val]
    apply Finset.sum_congr rfl
    intro x _
    simp only [of_erase_eq]
    split <;> simp_all
  simp_rw [Finsupp.single_apply] 
  rw [he,h]
  split <;> simp_all

def pushBase (g : Map K L) (a : K.Face n) : Chain L n :=
  if h : (a.val.image g.toFun).card = n then
    basis (⟨a.val.image g.toFun,g.face _ a.property.1,h⟩ : L.Face n)
  else 0

def push (g : Map K L) (n : Nat) : Chain K n →+ Chain L n := extend (pushBase g)

theorem push_single (g : Map K L) (a : K.Face n) (b : L.Face n) (c : Bit) :
    push g n (Finsupp.single a c) b =
      if a.val.image g.toFun = b.val then c else 0 := by
  classical
  rw [push,extend_single]
  unfold pushBase
  by_cases h : (a.val.image g.toFun).card = n
  · rw [dite_eq_left h]
    have hI : (⟨a.val.image g.toFun,g.face _ a.property.1,h⟩ : L.Face n) = b ↔
        a.val.image g.toFun=b.val := ⟨congrArg Subtype.val,fun h => by apply Subtype.ext; exact h⟩
    simp [basis,Finsupp.single_apply,hI]
  · rw [dite_eq_right h,smul_zero,Finsupp.zero_apply,ite_eq_right]
    intro he
    exact h (he ▸ b.property.2)

theorem push_comm (g : Map K L) (n : Nat) :
    (push g n).comp (d K n) = (d L n).comp (push g (n+1)) := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  ext b
  simp only [AddMonoidHom.comp_apply,d_single,map_sum,Finsupp.finsetSum_apply,push_single]
  have h := FacePush.incidence g.toFun a.val b.val (by rw [a.property.2,b.property.2])
  have he : (∑ x ∈ a.val.attach, (if (erase a x).val.image g.toFun=b.val then c else 0 : Bit)) =
      c * (∑ x ∈ a.val, (if (a.val.erase x).image g.toFun=b.val then 1 else 0 : Bit)) := by
    rw [Finset.mul_sum,← Finset.sum_attach a.val]
    apply Finset.sum_congr rfl
    intro x _
    change (if (a.val.erase x.val).image g.toFun=b.val then c else 0) = _
    split <;> simp_all
  rw [he,h]
  let S := a.val.image g.toFun
  by_cases hs : S.card=n+1
  · have ha : S.card=a.val.card := hs.trans a.property.2.symm
    have ha' : (a.val.image g.toFun).card = a.val.card := ha
    simp only [ha',true_and]
    change _ = d L n (push g (n+1) (Finsupp.single a c)) b
    rw [push,extend_single]
    unfold pushBase
    rw [dite_eq_left hs]
    simp only [basis,Finsupp.smul_single,smul_eq_mul,mul_one,d_coeff]
    split <;> simp_all
  · have ha : ¬ S.card=a.val.card := fun h => hs (h.trans a.property.2)
    have ha' : (a.val.image g.toFun).card ≠ a.val.card := ha
    simp only [ha',false_and,ite_false,mul_zero]
    change _ = d L n (push g (n+1) (Finsupp.single a c)) b
    rw [push,extend_single]
    unfold pushBase
    rw [dite_eq_right hs,smul_zero,map_zero,Finsupp.zero_apply]

/-- Removing two distinct vertices appears twice and cancels, even
when the ambient vertex set is infinite. -/
theorem dd (K : Complex V) (n : Nat) : (d K n).comp (d K (n+1)) = 0 := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  ext b
  change d K n (d K (n+1) (Finsupp.single a c)) b = 0
  rw [d_single]
  simp only [map_sum,Finsupp.finsetSum_apply,d_coeff]
  have he : (∑ x ∈ a.val.attach, (if b.val ⊆ (erase a x).val then c else 0 : Bit)) =
      ∑ x ∈ a.val, (if b.val ⊆ a.val.erase x then c else 0 : Bit) := by
    rw [← Finset.sum_attach a.val]
    rfl
  rw [he]
  by_cases h : b.val ⊆ a.val
  · have hx (x : V) : b.val ⊆ a.val.erase x ↔ x ∉ b.val := by
      constructor
      · intro H hx
        exact (Finset.mem_erase.mp (H hx)).1 rfl
      · intro H y hy
        exact Finset.mem_erase.mpr ⟨fun e => H (e ▸ hy),h hy⟩
    simp_rw [hx]
    rw [← Finset.sum_filter]
    have hf : a.val.filter (fun x => x ∉ b.val) = a.val \ b.val := by ext x; simp
    have hc : (a.val \ b.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset h,a.property.2,b.property.2]
      omega
    rw [hf,Finset.sum_const,hc,two_nsmul,← two_mul,show (2:Bit)=0 by decide,zero_mul]
  · apply Finset.sum_eq_zero
    intro x _
    exact ite_eq_right (fun H => h (H.trans (Finset.erase_subset _ _)))

def Cycle (x : Chain K n) : Prop :=
  match n with
  | 0 => True
  | k+1 => d K k x = 0

def Acyclic (K : Complex V) : Prop :=
  ∀ n (x : Chain K n), Cycle x → ∃ y : Chain K (n+1), d K n y = x

theorem push_cycle (g : Map K L) (x : Chain K n) (hx : Cycle x) :
    Cycle (push g n x) := by
  cases n with
  | zero => trivial
  | succ n =>
    change d K n x=0 at hx
    change d L n (push g (n+1) x)=0
    have H := DFunLike.congr_fun (push_comm g n) x
    change push g n (d K n x) = d L n (push g (n+1) x) at H
    rw [hx,map_zero] at H
    exact H.symm

private theorem image_retract (f : V → W) (g : W → V) (h : Function.LeftInverse g f)
    (a : Finset V) : (a.image f).image g = a := by
  rw [Finset.image_image]
  have he : g ∘ f = id := funext h
  rw [he,Finset.image_id]

theorem push_retract (g : Map K L) (j : Map L K)
    (hj : Function.LeftInverse j.toFun g.toFun) (n : Nat) :
    (push j n).comp (push g n) = AddMonoidHom.id (Chain K n) := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  have hs : (a.val.image g.toFun).card = n :=
    (Finset.card_image_of_injective a.val hj.injective).trans a.property.2
  let b : L.Face n := ⟨a.val.image g.toFun,g.face _ a.property.1,hs⟩
  have hpush : push g n (Finsupp.single a c) = Finsupp.single b c := by
    ext u
    rw [push_single]
    have he : a.val.image g.toFun=u.val ↔ b=u :=
      ⟨fun h => by apply Subtype.ext; exact h,congrArg Subtype.val⟩
    simp only [Finsupp.single_apply,he]
  ext x
  simp only [AddMonoidHom.comp_apply,hpush,AddMonoidHom.id_apply,push_single,Finsupp.single_apply]
  have h : b.val.image j.toFun = a.val := image_retract _ _ hj _
  have he : b.val.image j.toFun=x.val ↔ a=x := by
    rw [h]
    exact ⟨fun hh => by apply Subtype.ext; exact hh,congrArg Subtype.val⟩
  simp only [he]

/-- Finitely supported homology cannot vanish ambiently when a
simplicial retract has a nonbounding cycle. -/
theorem retract_acyclic (g : Map K L) (j : Map L K)
    (hj : Function.LeftInverse j.toFun g.toFun) (hL : Acyclic L) :
    Acyclic K := by
  intro n x hx
  obtain ⟨y,hy⟩ := hL n _ (push_cycle g x hx)
  refine ⟨push j (n+1) y,?_⟩
  have h := DFunLike.congr_fun (push_comm j n) y
  change push j n (d L n y) = d K n (push j (n+1) y) at h
  rw [← h,hy]
  exact DFunLike.congr_fun (push_retract g j hj n) x

#print axioms push_comm
#print axioms dd
#print axioms retract_acyclic
end
end Zaremsky.Simplicial.FiniteSupport
