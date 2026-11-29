import ZaremskyLastObstruction

namespace Zaremsky.TernarySamples
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.FlatRemoval
open Zaremsky.ResidualSamples Zaremsky.AffineBaseline Zaremsky.RecoveryCandidate
open Zaremsky.EighthSignLaw Zaremsky.TailContainer

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

noncomputable section

variable {P : Type*} [AddCommGroup P]

def residue (F : Word→Int) (A : IndexedFlat P) (x : Word) : Int := F x-physical A x
def typ (A : IndexedFlat P) (i : Index) : P→+Bit := probe A (generator i)
def sign (F : Word→Int) (A : IndexedFlat P) (i : Index) : Int :=
  gain F i*χ (generator i) A.center.val
def row (F : Word→Int) (A : IndexedFlat P) (a : Slot (residue F A)) (i : Index) : Int :=
  rows F a.1 i

theorem residue_props (F : Word→Int) (A : IndexedFlat P)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hDom : ∀ a∈labels,walsh (physical A) a≤walsh F a) :
    residue F A FlatRemoval.origin=4 ∧
    (∀ a∈labels,residue F A a%2=w a%2) ∧
    (∀ a∈labels,0≤walsh (residue F A) a) ∧
    (∀ a∈labels,walsh (residue F A) a%4096=0) := by
  refine ⟨by simp [residue,h0,physical_origin],?_,?_,?_⟩
  · intro a ha
    have H := physical_even A a
    have H' := hpar a ha
    unfold residue
    omega
  · intro a ha
    unfold residue
    rw [walsh_sub _ _ _ ha]
    exact sub_nonneg.mpr (hDom a ha)
  · intro a ha
    unfold residue
    rw [walsh_sub _ _ _ ha]
    exact FlatRemoval.removal_congruence F _ h0 (physical_origin A) hpar
      (fun x _=>physical_even A x) hDom a ha

theorem literal_sign (F : Word→Int)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (a : Label) (i : Index) : rows F a i=1 ∨ rows F a i= -1 := by
  unfold rows
  rcases gain_sign F hpar hcap i with h|h <;>
    rcases chi_cases (generator i) a.val with h'|h' <;> simp [h,h']

/-- Exact moments after removing a mass-two flat. Each coordinate
is normalized by its own first sign. -/
theorem moments [DecidableEq (P→+Bit)] (F : Word→Int) (A : IndexedFlat P)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hDom : ∀ a∈labels,walsh (physical A) a≤walsh F a) :
    (∀ i,(∑ a : Slot (residue F A),row F A a i)=4-(if typ A i=0 then 8*sign F A i else 0)) ∧
    (∀ i j k,i≠j → i≠k → j≠k →
      (∑ a : Slot (residue F A),row F A a i*row F A a j*row F A a k)=
        if typ A k=typ A i+typ A j then -8*sign F A i*sign F A j*sign F A k else 0) := by
  classical
  obtain ⟨hD,hP,hpos,hdiv⟩ := residue_props F A h0 hpar hDom
  refine ⟨fun i=>?_,fun i j k hij hik hjk=>?_⟩
  · have hg : gain F i*F (generator i)=1 := by
      have H : F (generator i)=gain F i := rfl
      rw [H]
      rcases gain_sign F hpar hcap i with h|h <;> rw [h] <;> decide
    change (∑ a : Slot (residue F A),gain F i*χ (generator i) a.1.val)=_
    rw [←Finset.mul_sum,sum_slots_character _ hpos hdiv _ (generator_mem i)]
    have ht := first_moment A generator (gain F i) i
    change gain F i*physical A (generator i) =
      if typ A i=0 then 2*sign F A i else 0 at ht
    change gain F i*(4*(F (generator i)-physical A (generator i)))=_
    calc
      _ = 4*(gain F i*F (generator i))-4*(gain F i*physical A (generator i)) := by ring
      _ = _ := by
        rw [hg,ht]
        by_cases h : typ A i=0
        · rw [ite_eq_left h,ite_eq_left h]; ring
        · rw [ite_eq_right h,ite_eq_right h]; ring
  · let x := triple generator i j k
    have hx : x∈labels := xor_mem _ _ (xor_mem _ _ (generator_mem i) (generator_mem j)) (generator_mem k)
    have hF : F x=0 := by
      have hC := hcap x hx
      have hW : w x=0 := w_triple i j k hij hik hjk
      rw [hW] at hC
      omega
    have hh (a : Slot (residue F A)) :
        row F A a i*row F A a j*row F A a k=(gain F i*gain F j*gain F k)*χ x a.1.val := by
      change _=(gain F i*gain F j*gain F k)*χ (triple generator i j k) a.1.val
      rw [chi_triple generator generator_mem]
      unfold row rows
      ring
    simp only [hh,←Finset.mul_sum,sum_slots_character _ hpos hdiv _ hx]
    change (gain F i*gain F j*gain F k)*(4*(F x-physical A x))=_
    rw [hF,zero_sub]
    have h := third_moment A generator generator_mem 1 (by decide) i j k
    simp only [one_mul,baseSign] at h
    change physical A x =
      if typ A k=typ A i+typ A j then
        2*χ (generator i) A.center.val*χ (generator j) A.center.val*χ (generator k) A.center.val else 0 at h
    rw [h]
    by_cases hc : typ A k=typ A i+typ A j
    · rw [ite_eq_left hc,ite_eq_left hc]
      unfold sign
      ring
    · rw [ite_eq_right hc,ite_eq_right hc]
      ring

#print axioms residue_props
#print axioms moments
end
end Zaremsky.TernarySamples
