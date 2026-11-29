import ZaremskyEighthGoodPair

namespace Zaremsky.EighthSignLaw
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.RecoveryCandidate Zaremsky.TailContainer
open Zaremsky.DiagonalFour Zaremsky.QuadraticMaskSpectrum Zaremsky.Fourier
open Zaremsky.PhysicalSubsets Zaremsky.PolarPhysical Zaremsky.EighthGoodPair
open Zaremsky.EighthMask Zaremsky.WalshNorm Zaremsky.ResidualSamples

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

noncomputable section

def gain (F : Word→Int) (i : Index) : Int := F (generator i)

def rows (F : Word→Int) (a : Label) (i : Index) : Int :=
  gain F i * χ (generator i) a.val

theorem gain_sign (F : Word→Int)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a)) (i : Index) :
    gain F i=1 ∨ gain F i= -1 := by
  have hP := hpar _ (generator_mem i)
  have hC := hcap _ (generator_mem i)
  rw [w_generator] at hP hC
  norm_num at hP hC
  unfold gain
  omega

private theorem phase_cast : ∀ b : Bool,phase (toBit b)=sgn b := by decide

private theorem row_char (a : Label) (T : Finset Index) :
    χ (encode (argument T)).val a.val = ∏ i∈T,χ (generator i) a.val := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [argument,Finset.sum_empty,Finset.prod_empty,encode_zero,chi_symm,FlatRemoval.chi_origin]
  | insert i T hi ih =>
    rw [argument,Finset.sum_insert hi,encode_add,Finset.prod_insert hi]
    have HH := chi_xorWord a.val (encode (gen i)).val (encode (argument T)).val
      ((mem_words_length (encode (gen i)).property).trans (mem_words_length (encode (argument T)).property).symm)
    change χ (xorWord (encode (gen i)).val (encode (argument T)).val) a.val = _
    rw [HH,encode_gen,ih]

private theorem all_arg_zero : argument (Finset.univ:Finset Index)=0 := by
  funext j
  have H := physical_arg (Finset.univ:Finset Index) (some j)
  rw [Finset.card_univ,show Fintype.card Index=15 by decide,
    ite_eq_left (Finset.mem_univ _),show ((15:Nat):Bit)+1=0 by decide] at H
  exact H

theorem moment (F : Word→Int) (hpos : ∀ a∈labels,0≤walsh F a)
    (hdiv : ∀ a∈labels,walsh F a%2048=0) (T : Finset Index) :
    (∑ a : Label,(counts F a:Int)*(∏ i∈T,rows F a i)) =
      (∏ i∈T,gain F i)*8*F (encode (argument T)).val := by
  let x := encode (argument T)
  have hW (a : Label) : walsh F a.val=2048*(counts F a:Int) := by
    have h := hdiv _ a.property
    rw [counts_cast F hpos]
    omega
  have h := walsh_involution F x.val x.property
  rw [walsh_sum] at h
  simp only [hW,mul_assoc,←Finset.mul_sum] at h
  have he : (∑ a : Label,(counts F a:Int)*χ x.val a.val)=8*F x.val := by omega
  have hProd (a : Label) : (∏ i∈T,rows F a i)=(∏ i∈T,gain F i)*χ x.val a.val := by
    change (∏ i∈T,rows F a i)=(∏ i∈T,gain F i)*χ (encode (argument T)).val a.val
    simp only [rows,Finset.prod_mul_distrib,row_char a T]
  simp only [hProd,mul_left_comm _ (∏ i∈T,gain F i),←Finset.mul_sum,he]
  ring

/-- The exact eight-unit sample law with every singleton first moment
normalized to +1. The normalization does not assume a common twist. -/
def signLaw (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) (hdiv : ∀ a∈labels,walsh F a%2048=0) :
    Law Label Index where
  n := counts F
  y := rows F
  mass := by exact_mod_cast counts_sum F h0 hpos hdiv
  sign := fun a i=>by
    unfold rows
    rcases gain_sign F hpar hcap i with h|h <;>
      rcases chi_cases (generator i) a.val with h'|h' <;> simp [h,h']
  inj := by
    intro a b heq
    obtain ⟨v,hv⟩ := encode_surj a
    obtain ⟨u,hu⟩ := encode_surj b
    have h : v=u := by
      apply generator_probe_injective WalshDual.whole
      funext i
      have he := congrFun heq i
      change gain F i*χ (generator i) a.val=gain F i*χ (generator i) b.val at he
      have hGain : gain F i≠0 := by
        rcases gain_sign F hpar hcap i with h|h <;> rw [h] <;> decide
      have hc := (mul_left_cancel₀ hGain he)
      rw [←hv,←hu] at hc
      apply (show Function.Injective phase by decide)
      change phase (toBit (dot (generator i) (encode v).val)) =
        phase (toBit (dot (generator i) (encode u).val))
      simp only [phase_cast]
      exact hc
    rw [←hv,←hu,h]
  s := ∏ i,gain F i
  prod := fun a=>by
    simp only [rows,Finset.prod_mul_distrib]
    rw [←row_char,all_arg_zero,encode_zero,chi_symm,FlatRemoval.chi_origin,mul_one]
  first := fun i=>by
    have h := moment F hpos hdiv ({i}:Finset Index)
    simp only [Finset.prod_singleton,argument,Finset.sum_singleton,encode_gen] at h
    rw [←show gain F i=F (generator i) from rfl] at h
    rcases gain_sign F hpar hcap i with he|he <;> rw [he] at h <;> norm_num at h <;> exact h
  third := by
    classical
    intro i j k hij hik hjk
    let T := ({i,j,k}:Finset Index)
    have hT : T.card=3 := by simp [T,Finset.card_insert_of_notMem,hij,hik,hjk]
    have hw := w_arg T
    rw [hT] at hw
    norm_num at hw
    have hc := hcap _ (encode (argument T)).property
    rw [hw] at hc
    have hF : F (encode (argument T)).val=0 := by norm_num at hc; omega
    have h := moment F hpos hdiv T
    rw [hF,mul_zero] at h
    have hP (a : Label) : (∏ l∈T,rows F a l)=rows F a i*rows F a j*rows F a k := by
      simp [T,Finset.prod_insert,hij,hik,hjk,mul_assoc]
    simpa only [hP] using h

theorem signLaw_good (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) (hdiv : ∀ a∈labels,walsh F a%2048=0)
    (i j : Index) (hij : i≠j)
    (hf : F (encode (argument ({i,j}:Finset Index))).val=5 ∨
      F (encode (argument ({i,j}:Finset Index))).val= -5) :
    (signLaw F h0 hpar hcap hpos hdiv).good i j := by
  classical
  let M := signLaw F h0 hpar hcap hpos hdiv
  let P := ∑ a : Label,(counts F a:Int)*(rows F a i*rows F a j)
  refine ⟨hij,?_⟩
  change P=40
  have h := moment F hpos hdiv ({i,j}:Finset Index)
  simp only [Finset.prod_pair hij] at h
  change P = gain F i*gain F j*8*F (encode (argument ({i,j}:Finset Index))).val at h
  have hP : P=40 ∨ P= -40 := by
    rcases gain_sign F hpar hcap i with h₁|h₁ <;> rcases gain_sign F hpar hcap j with h₂|h₂ <;>
      rcases hf with h₃|h₃ <;> rw [h₁,h₂,h₃] at h <;> norm_num at h <;> first | exact Or.inl h | exact Or.inr h
  have H (a : Label) : 0≤(M.n a:Int)*(1-M.y a i-M.y a j+M.y a i*M.y a j) := by
    rcases M.sign a i with h|h <;> rcases M.sign a j with h'|h' <;> rw [h,h'] <;> norm_num
  have hNon := Finset.sum_nonneg (s:=(Finset.univ:Finset Label)) (fun a _=>H a)
  simp only [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,M.mass,M.first] at hNon
  change 0≤48-8-8+P at hNon
  omega

#print axioms moment
#print axioms signLaw
#print axioms signLaw_good
end
end Zaremsky.EighthSignLaw
