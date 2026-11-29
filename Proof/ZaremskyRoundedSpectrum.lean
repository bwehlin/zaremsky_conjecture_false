import ZaremskyRoundingSixteen

namespace Zaremsky.RoundedSpectrum
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.ResidualSamples Zaremsky.WalshNorm Zaremsky.TwoFlatObstruction Zaremsky.RoundingScalars

set_option maxRecDepth 4096
noncomputable section

def carryWord (q : Label → Int) (x : Word) : Int :=
  if h : x∈labels then q ⟨x,h⟩ else 0

def lift (q : Label → Int) (F : Word → Int) (x : Word) : Int :=
  F x - walsh (carryWord q) x/2

def negativeSumOn (q : Label → Int) (x : Word) (S : Finset Label) : Int :=
  ∑ a ∈ S, if χ x a.val= -1 then q a else 0

abbrev negativeSum (q : Label → Int) (x : Word) : Int := negativeSumOn q x Finset.univ

theorem carry_transform (q : Label → Int) (x : Word) :
    walsh (carryWord q) x = (∑ a,q a)-2*negativeSum q x := by
  change (labels.map (fun a => carryWord q a*χ x a)).sum = _
  rw [← sum_labels]
  have he (a : Label) : carryWord q a.val*χ x a.val =
      q a-2*(if χ x a.val= -1 then q a else 0) := by
    unfold carryWord
    rw [dite_eq_left a.property]
    rcases chi_cases x a.val with h|h
    · simp [h]
    · simp [h]; ring
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,negativeSum,negativeSumOn]

theorem carry_even (q : Label → Int) (h : (∑ a,q a)%2=0) (x : Word) :
    walsh (carryWord q) x%2=0 := by
  rw [carry_transform]
  omega

theorem physical_eq (q : Label → Int) (h : (∑ a,q a)%2=0) (F : Word → Int) (x : Word) :
    2*lift q F x=2*F x-walsh (carryWord q) x := by
  have he := carry_even q h x
  unfold lift
  omega

theorem rounded_raw (q : Label → Int) (h : (∑ a,q a)%2=0) (F : Word → Int) (a : Label) :
    walsh (lift q F) a.val=walsh F a.val-8192*q a := by
  have he : (fun x => 2*lift q F x) = fun x => 2*F x-walsh (carryWord q) x :=
    funext (physical_eq q h F)
  have hh := congrArg (fun f : Word → Int => walsh f a.val) he
  rw [scale,walsh_sub _ _ _ a.property,scale,walsh_involution _ _ a.property] at hh
  unfold carryWord at hh
  rw [dite_eq_left a.property] at hh
  have hc : (⟨a.val,a.property⟩ : Label)=a := Subtype.ext rfl
  rw [hc] at hh
  omega

def tweakOn (q : Label → Int) (S : Finset Label) : V →+ Bit where
  toFun v := ∑ a ∈ S, (q a:Bit) * probe full a.val v
  map_zero' := by simp
  map_add' x y := by simp only [map_add,mul_add,Finset.sum_add_distrib]

abbrev tweak (q : Label → Int) : V →+ Bit := tweakOn q Finset.univ

private theorem negativeSum_cast_on (q : Label → Int) (v : V) (S : Finset Label) :
    (negativeSumOn q (encode v).val S : Bit) = tweakOn q S v := by
  unfold negativeSumOn
  rw [Int.cast_sum]
  change (_:Bit)=∑ a ∈ S, (q a:Bit)*probe full a.val v
  apply Finset.sum_congr rfl
  intro a _
  rw [chi_symm]
  change ((if χ a.val (encode v).val= -1 then q a else 0 : Int):Bit) =
      (q a:Bit)*toBit (dot a.val (encode v).val)
  unfold χ
  cases dot a.val (encode v).val <;> simp [sgn,toBit]

theorem negativeSum_cast (q : Label → Int) (v : V) :
    (negativeSum q (encode v).val : Bit)=tweak q v :=
  negativeSum_cast_on q v Finset.univ

/-- A global even carry subtracts an integer kernel and changes parity
only by an affine character; it does not alter its polar form. -/
theorem rounded_parity (q : Label → Int) (h : (∑ a,q a)%2=0) (F : Word → Int)
    (hf : ∀ x∈labels, F x%2=w x%2) (v : V) :
    (lift q F (encode v).val : Bit) =
      (w (encode v).val:Bit) - ((∑ a,q a)/2:Int) + tweak q v := by
  have he := physical_eq q h F (encode v).val
  rw [carry_transform] at he
  have hh : lift q F (encode v).val =
      F (encode v).val-(∑ a,q a)/2+negativeSum q (encode v).val := by omega
  rw [hh,Int.cast_add,Int.cast_sub,negativeSum_cast,
    (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (hf _ (encode v).property)]

/-- This interface is the exact arithmetic output of the denominator-sixteen
rounding argument. Its only remaining use is the analytic square lower bound. -/
theorem sixteen_round (F : Word → Int) (n : Label → Nat)
    (hn : ∑ i,n i=96) (hm : (∑ i,n i/2)≤16)
    (hwalsh : ∀ a : Label, walsh F a.val=1024*(n a:Int))
    (hpar : ∀ x∈labels, F x%2=w x%2) :
    (∑ i,(n i:Int)^2)≤200 ∨
      ∃ (G : Word → Int) (c : Bit) (L : V →+ Bit),
        (∀ v : V, (G (encode v).val:Bit)=(w (encode v).val:Bit)+c+L v) ∧
        (∑ a : Label, walsh G a.val^2) ≤ 1024^2*192 ∧
        rawNorm G ≤ 1024*96 ∧
        (∑ a : Label, max (|walsh G a.val|-walsh F a.val) 0) ≤ 1024*2 := by
  rcases RoundingSixteen.rounding n hn hm with h | ⟨q,hq,hSq,hAbs,hOver⟩
  · exact Or.inl h
  right
  let G := lift q F
  have hraw (a : Label) : walsh G a.val = 1024*residue (n a) (q a) := by
    change walsh (lift q F) a.val=_
    rw [rounded_raw q hq F,hwalsh]
    unfold residue
    ring
  refine ⟨G,-(((∑ a,q a)/2:Int):Bit),tweak q,?_,?_,?_,?_⟩
  · intro v
    change (lift q F (encode v).val:Bit)=_
    exact (rounded_parity q hq F hpar v).trans (by rw [sub_eq_add_neg])
  · simp only [hraw,mul_pow,← Finset.mul_sum]
    nlinarith only [hSq]
  · change (∑ a : Label, |walsh G a.val|)≤_
    simp only [hraw,abs_mul,show |(1024:Int)|=1024 by decide,← Finset.mul_sum]
    omega
  · have H (a : Label) : max (|walsh G a.val|-walsh F a.val) 0 =
        1024*max (|residue (n a) (q a)|-(n a:Int)) 0 := by
      rw [hraw,hwalsh,abs_mul,show |(1024:Int)|=1024 by decide,← mul_sub]
      by_cases h : 0≤|residue (n a) (q a)|-(n a:Int)
      · rw [max_eq_left (by omega),max_eq_left h]
      · rw [max_eq_right (by omega),max_eq_right (by omega),mul_zero]
    simp only [H,← Finset.mul_sum]
    omega

#print axioms sixteen_round
end
end Zaremsky.RoundedSpectrum
