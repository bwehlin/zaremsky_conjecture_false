import ZaremskyGeneralQuadraticCase

namespace Zaremsky.ExcludeSevenSix
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.MaskChart Zaremsky.QuadraticWeight Zaremsky.CubicSlices

theorem weight_mask (F : Word→Int) (k : Int) :
    weight (mask F k) = (Finset.univ.filter (fun a : Label => (walsh F a.val/k)%2=1)).card := by
  classical
  let e := QuadraticMaskSpectrum.wordEquiv
  have he (a : Label) : mask F k (e.symm a)=1 ↔ (walsh F a.val/k)%2=1 := by
    have hh : mask F k (e.symm a)=1 ↔ (walsh F (e (e.symm a)).val/k)%2=1 :=
      ZMod.intCast_eq_intCast_iff' _ 1 2
    rwa [e.apply_symm_apply] at hh
  refine (CubicCoordinates.weight_congr (mask F k) e.symm).symm.trans ?_
  exact congrArg Finset.card (Finset.filter_congr (fun a _ => he a))

private def initial (F : Word→Int) (k : Int) (m r : Nat)
    (hc : Fintype.card V=2^r*m) (hd : degree r (mask F k))
    (hw : m≤weight (mask F k) ∧ weight (mask F k)<2*m) : Chart F k m r where
  H := V
  incl := AddMonoidHom.id V
  injective := Function.injective_id
  b := 0
  q := mask F k
  card := hc
  degree := hd
  hweight := hw
  eval x := by simp
  off x h := (h ⟨x,by simp⟩).elim

private theorem contradiction (F : Word→Int) (j : Int) (m r : Nat)
    (hr : 3≤r) (hcase : (j=16 ∧ m=256) ∨ (j=32 ∧ m=128))
    (hc : Fintype.card V=2^r*m) (hd : degree r (mask F (8*j)))
    (hw : m≤weight (mask F (8*j)) ∧ weight (mask F (8*j))<2*m)
    (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : False := by
  have hm : 102<m := by rcases hcase with h|h <;> omega
  have hj : 0<8*j := by rcases hcase with h|h <;> omega
  have hkm : (8*j)*(m:Int)=32768 := by rcases hcase with ⟨hJ,hM⟩|⟨hJ,hM⟩ <;> rw [hJ,hM] <;> decide
  obtain ⟨C,hq⟩ := MaskReduction.quadratic hm hj hkm h0 hpar hcap hpos r hr
    (initial F (8*j) m r hc hd hw)
  exact GeneralQuadraticCase.impossible C hq hcase h0 hpar hcap hpos

/-- All raw coefficients of an original candidate are divisible by 256:
least normalized denominator 128 is impossible. -/
theorem raw_divisible_256 (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : ∀ a∈labels,walsh F a%256=0 := by
  rcases IntermediateMasks.candidate_sextic F h0 hpar hcap hpos with h|⟨hd,hlo,hhi⟩
  · exact h
  exfalso
  apply contradiction F 16 256 6 (by decide) (Or.inl ⟨rfl,rfl⟩) _ hd _ h0 hpar hcap hpos
  · rw [←Nat.card_eq_fintype_card,AffineFibers.ambient_card]; decide
  · rw [weight_mask]
    exact ⟨hlo,hhi⟩

/-- All raw coefficients of an original candidate are divisible by 512:
least normalized denominator 64 is impossible as well. -/
theorem raw_divisible_512 (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) : ∀ a∈labels,walsh F a%512=0 := by
  rcases IntermediateMasks.low_weight_step F 6 (by decide) h0 hpar hcap hpos
    (raw_divisible_256 F h0 hpar hcap hpos) with h|⟨hd,hlo,hhi⟩
  · exact h
  exfalso
  apply contradiction F 32 128 7 (by decide) (Or.inr ⟨rfl,rfl⟩) _ hd _ h0 hpar hcap hpos
  · rw [←Nat.card_eq_fintype_card,AffineFibers.ambient_card]; decide
  · rw [weight_mask]
    exact ⟨hlo,hhi⟩

/-- It remains to exclude exactly the three least denominators 8, 16 and 32. -/
def Remaining : Prop :=
  ∀ F : Word→Int,
    F FlatRemoval.origin=6 →
    (∀ x∈labels,F x%2=w x%2) →
    (∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x)) →
    (∀ x∈labels,0≤walsh F x) →
    (∀ x∈labels,walsh F x%512=0) →
    ∀ x∈labels,walsh F x%4096=0

open Zaremsky.Simplicial Zaremsky.Simplicial.FiniteSupport Zaremsky.BoxSmith

theorem original_manhattan_rips_noncontractible_of_remaining
    (hmid : Remaining) : ¬ ContractibleSpace (WeakRealization (cliqueComplex latticeAdj)) :=
  ExcludeEight.original_manhattan_rips_noncontractible_of_remaining
    (fun F h0 hp hc hpos _ => hmid F h0 hp hc hpos (raw_divisible_512 F h0 hp hc hpos))

#print axioms raw_divisible_256
#print axioms raw_divisible_512
#print axioms original_manhattan_rips_noncontractible_of_remaining
end Zaremsky.ExcludeSevenSix
