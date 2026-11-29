import ZaremskyPolarCoordinates

namespace Zaremsky.PolarPhysical
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.PolarCoordinates Zaremsky.RecoveryCandidate Zaremsky.WeightedBent

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

def physicalBit (v : V) : Index → Bit
  | none => ∑ i, v i
  | some i => v i

def weight (v : V) : Nat := ∑ i : Index, (physicalBit v i).val

theorem physical_add (v w : V) (i : Index) :
    physicalBit (v+w) i=physicalBit v i+physicalBit w i := by
  cases i <;> simp [physicalBit,Finset.sum_add_distrib]

private theorem bits_ofFn {n : Nat} (f : Fin n → Bool) :
    bits (List.ofFn f) = ∑ i, (f i).toNat := by
  induction n with
  | zero => simp [List.ofFn_zero,bits]
  | succ n ih => rw [List.ofFn_succ,bits,Fin.sum_univ_succ,ih]

private theorem dot_ofFn {n : Nat} (f g : Fin n → Bool) :
    toBit (dot (List.ofFn f) (List.ofFn g)) = ∑ a, toBit (f a)*toBit (g a) := by
  have hx : ∀ a b, toBit (xor a b)=toBit a+toBit b := by decide
  have ha : ∀ a b, toBit (a && b)=toBit a*toBit b := by decide
  induction n with
  | zero => simp [List.ofFn_zero,dot,toBit]
  | succ n ih => rw [List.ofFn_succ,List.ofFn_succ,dot,hx,ha,ih,Fin.sum_univ_succ]

private theorem bit_bool (u : Bit) : toBit (encodeBool u)=u := by revert u; decide
private theorem val_bool (u : Bit) : (encodeBool u).toNat=u.val := by revert u; decide

private theorem bits_enc (v : V) : bits (encode v).val=∑ i, (v i).val := by
  change bits (List.ofFn fun i => encodeBool (v i))=_
  simp only [bits_ofFn,val_bool]

private theorem parity_enc (v : V) : ((bits (encode v).val : Nat):Bit)=∑ i,v i := by
  rw [bits_enc,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val]

theorem weight_eq (v : V) : weight v=fullWeight (encode v).val := by
  unfold weight fullWeight
  rw [Fintype.sum_option]
  change (∑i : Fin 14,v i).val + (∑ i : Fin 14, (v i).val) = _
  rw [← parity_enc,ZMod.val_natCast,← bits_enc,add_comm]

theorem weight_card (v : V) :
    weight v = (Finset.univ.filter (fun i : Index => physicalBit v i=1)).card := by
  unfold weight
  have h (b : Bit) : b.val=(if b=1 then 1 else 0) := by revert b; decide
  simp only [h,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  rfl

theorem weight_le (v : V) : weight v≤15 := by
  rw [weight_card]
  have h := Finset.card_filter_le (s := (Finset.univ : Finset Index)) (p := fun i => physicalBit v i=1)
  simpa [Index,SparseBaseline.Coord] using h

private theorem parity_bit (a b : V) :
    (polarValue (encode a).val (encode b).val : Bit) =
      ∑ i : Index, physicalBit a i*physicalBit b i := by
  rw [Fintype.sum_option]
  have hh :
      (toBit (dot (encode a).val (encode b).val)) = ∑ i, a i*b i := by
    change toBit (dot (List.ofFn fun i => encodeBool (a i)) (List.ofFn fun i => encodeBool (b i)))=_
    simp only [dot_ofFn,bit_bool]
  have hcast (z : Bool) : (z.toNat : Bit)=toBit z := by cases z <;> decide
  unfold polarValue
  have hm (z : Int) : ((z%2:Int):Bit)=(z:Bit) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (by omega)
  rw [hm]
  push_cast
  rw [hcast,hh]
  simp only [hm,Int.cast_natCast,parity_enc,physicalBit]
  ring

theorem pairing_bit (a b : V) :
    pairing a b = (phase (∑ i : Index, physicalBit a i*physicalBit b i):ℚ) := by
  rw [pairing_sym a b]
  change (χ (polarFrequency (encode b).val) (encode a).val:ℚ)=_
  rw [polarFrequency_sign _ _ ((mem_words_length (encode a).property).trans
      (mem_words_length (encode b).property).symm),← parity_bit]
  have h : polarValue (encode a).val (encode b).val=0 ∨ polarValue (encode a).val (encode b).val=1 := by
    unfold polarValue
    omega
  rcases h with h|h <;> norm_num [h,phase]

def gen (i : Index) : V := fun j => if some j=i then 0 else 1

theorem encode_gen (i : Index) : (encode (gen i)).val=generator i := by
  change List.ofFn (fun j => encodeBool (gen i j))=SparseBaseline.om (omits i)
  unfold SparseBaseline.om
  apply congrArg List.ofFn
  funext j
  cases i <;> simp [gen,omits,encodeBool,show (0:Bit)≠1 by decide]

theorem physical_gen (i j : Index) : physicalBit (gen i) j=if j=i then 0 else 1 := by
  cases j with
  | some j => rfl
  | none =>
    cases i with
    | none =>
      simp [physicalBit,gen,SparseBaseline.Coord,nsmul_eq_mul]
      decide
    | some i =>
      have H : (∑ j : Fin 14, (if j=i then 0 else 1 : Bit))=1 := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i)]
        have h (j : Fin 14) (hj : j∈Finset.univ.erase i) : (if j=i then 0 else 1 : Bit)=1 :=
          ite_eq_right (Finset.mem_erase.mp hj).1
        rw [Finset.sum_congr rfl h]
        simp only [ite_true,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one,
          Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
        decide
      simpa [physicalBit,gen] using H

theorem pairing_gen (a : V) (i : Index) :
    pairing a (gen i)=(phase (physicalBit a i):ℚ) := by
  rw [pairing_bit]
  apply congrArg (fun x : Bit => (phase x:ℚ))
  simp only [physical_gen,mul_ite,mul_zero,mul_one]
  have hz : (∑ j : Index, physicalBit a j)=0 := by
    rw [Fintype.sum_option]
    simp only [physicalBit,CubicNormalForm.binary_add_self]
  have h := Finset.sum_erase_add Finset.univ (physicalBit a) (Finset.mem_univ i)
  rw [hz] at h
  have he : (∑ j : Index, if j=i then 0 else physicalBit a j) =
      ∑ j ∈ Finset.univ.erase i, physicalBit a j := by
    have h₀ := Finset.sum_erase_add Finset.univ (fun j : Index => if j=i then 0 else physicalBit a j)
      (Finset.mem_univ i)
    simp only [ite_true,add_zero] at h₀
    rw [← h₀]
    exact Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1)
  rw [he]
  have hh (x y : Bit) : x+y=0 → x=y := by revert x y; decide
  exact hh _ _ h

def edge (a b : V) : Prop := weight (a+b)=14
instance (a b : V) : Decidable (edge a b) := by unfold edge; infer_instance

theorem edge_sym (a b : V) : edge a b ↔ edge b a := by unfold edge; rw [add_comm]

theorem edge_triangle_free (a b c : V) (hab : edge a b) (hac : edge a c) : ¬ edge b c := by
  classical
  intro hbc
  have onezero (v : V) (hv : weight v=14) : ∃ i : Index, ∀ j, j≠i → physicalBit v j=1 := by
    let E := Finset.univ.filter (fun i : Index => physicalBit v i=1)
    have hE : E.card=14 := (weight_card v).symm.trans hv
    let N := (Finset.univ : Finset Index) \ E
    have hN : N.card=1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ E),Finset.card_univ,hE]
      simp [Index,SparseBaseline.Coord]
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hN
    refine ⟨i,fun j hj => ?_⟩
    by_contra hn
    have h : j∈N := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => hn (Finset.mem_filter.mp h).2⟩
    exact hj (Finset.mem_singleton.mp (hi ▸ h))
  obtain ⟨i,hi⟩ := onezero (a+b) hab
  obtain ⟨j,hj⟩ := onezero (a+c) hac
  have hEq : a+b+(a+c)=b+c := by
    rw [← add_assoc,add_right_comm a b a,CubicNormalForm.binary_add_self,zero_add]
  have hsub : (Finset.univ.filter fun k : Index => physicalBit (b+c) k=1) ⊆ {i,j} := by
    intro k hk
    by_contra hn
    have hki : k≠i := fun h => hn (by simp [h])
    have hkj : k≠j := fun h => hn (by simp [h])
    have he := (Finset.mem_filter.mp hk).2
    rw [← hEq,physical_add,hi k hki,hj k hkj] at he
    exact (by decide : (1:Bit)+1≠1) he
  have hc := Finset.card_le_card hsub
  have hp := Finset.card_insert_le i ({j}:Finset Index)
  rw [← weight_card,show weight (b+c)=14 from hbc] at hc
  simp only [Finset.card_singleton] at hp
  omega

theorem bit_distance_sum (a b : V) :
    (∑ i : Index, (1-(phase (physicalBit a i):ℚ)*(phase (physicalBit b i):ℚ))) =
      2*(weight (a+b):ℚ) := by
  have h (s t : Bit) : 1-(phase s:ℚ)*(phase t:ℚ)=2*((s+t).val:ℚ) := by
    have he : 1-phase s*phase t=2*((s+t).val:Int) := by revert s t; decide
    exact_mod_cast he
  simp only [h,← physical_add,← Finset.mul_sum,weight,Nat.cast_sum]


def test (i : Index) (x : V) : ℚ := phase (physicalBit x i)
def K (F : Word → Int) (x y : V) : ℚ := WeightedBent.transform pairing (coeff F) (x+y)

theorem nu_nonneg (F : Word → Int) (hpos : ∀ x∈labels,0≤walsh F x) (x : V) : 0≤coeff F x := by
  unfold coeff
  exact div_nonneg (by exact_mod_cast hpos _ (frequency x).property) (by norm_num)

theorem nu_mass (F : Word → Int) (h₀ : F FlatRemoval.origin=6) : (∑ x : V, coeff F x)=6 := by
  have h := spectral_transform F (0:V)
  have hH (x : V) : pairing x 0=1 := by
    unfold pairing
    rw [encode_zero,FlatRemoval.chi_origin]
    norm_num
  unfold WeightedBent.transform at h
  simp only [hH,mul_one,encode_zero,h₀] at h
  exact_mod_cast h

theorem nu_moment (F : Word → Int)
    (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (i : Index) : (∑ x : V, coeff F x*test i x)^2=1 := by
  have h := spectral_transform F (gen i)
  unfold WeightedBent.transform at h
  simp only [pairing_gen,encode_gen] at h
  have hP := hpar _ (generator_mem i)
  have hC := hcap _ (generator_mem i)
  rw [w_generator] at hP hC
  have hcase : F (generator i)=1 ∨ F (generator i)= -1 := by norm_num at hC; omega
  change (∑ x, coeff F x*(phase (physicalBit x i):ℚ))^2=1
  rw [h]
  rcases hcase with h'|h' <;> norm_num [h']

theorem kernel_bound (F : Word → Int)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (x y : V) : |K F x y| ≤ 6-(∑ i : Index, (1-test i x*test i y))/4+(if edge x y then 2 else 0) := by
  change |WeightedBent.transform pairing (coeff F) (x+y)|≤
    6-(∑ i : Index, (1-(phase (physicalBit x i):ℚ)*(phase (physicalBit y i):ℚ)))/4+
      if edge x y then 2 else 0
  rw [spectral_transform,bit_distance_sum,← Int.cast_abs]
  have hm := hcap _ (encode (x+y)).property
  have hN := weight_le (x+y)
  have hE : weight (x+y)%2=0 := by
    rw [weight_eq]
    unfold fullWeight
    omega
  have hW : w (encode (x+y)).val=6-(weight (x+y)/2:Nat) := by
    rw [w,← weight_eq]
    omega
  have hw₂ : ((weight (x+y)/2:Nat):ℚ)=(weight (x+y):ℚ)/2 := by
    have h : (weight (x+y)/2:Nat)*2=weight (x+y) := by omega
    have hh : ((weight (x+y)/2:Nat):ℚ)*2=(weight (x+y):ℚ) := by exact_mod_cast h
    linarith
  have hI : |F (encode (x+y)).val| ≤ |w (encode (x+y)).val| := by
    rw [abs_le,abs_eq_max_neg]
    exact hm
  have hQ : (|F (encode (x+y)).val|:ℚ) ≤ |(w (encode (x+y)).val:ℚ)| := by exact_mod_cast hI
  rw [hW] at hQ
  simp only [Int.cast_sub,Int.cast_ofNat,Int.cast_natCast] at hQ
  rw [hw₂] at hQ
  rw [Int.cast_abs]
  by_cases h : edge x y
  · have he : weight (x+y)=14 := h
    rw [ite_eq_left h]
    norm_num [he] at hQ ⊢
    exact hQ
  · have he : weight (x+y)≤12 := by
      change weight (x+y)≠14 at h
      omega
    have he' : (weight (x+y):ℚ) ≤12 := by exact_mod_cast he
    have h6 : (0:ℚ)≤6-(weight (x+y):ℚ)/2 := by linarith only [he']
    rw [abs_of_nonneg h6] at hQ
    rw [ite_eq_right h,add_zero]
    linarith


theorem original_base_bound (F : Word → Int)
    (h0 : F FlatRemoval.origin=6) (hpar : ∀ x∈labels,F x%2=w x%2)
    (hcap : ∀ x∈labels,-max (w x) (-w x)≤F x ∧ F x≤max (w x) (-w x))
    (hpos : ∀ x∈labels,0≤walsh F x) :
    (∑ x : V, ∑ y : V, coeff F x*coeff F y*|K F x y|) ≤ 36*161/48 := by
  have hcard : Fintype.card Index=15 := by simp [Index,SparseBaseline.Coord]
  apply WeightedBase.base_bound (coeff F) edge test (K F) hcard
    (nu_nonneg F hpos) (nu_mass F h0) edge_sym edge_triangle_free (nu_moment F hpar hcap)
  intro x y
  by_cases h : edge x y
  · simpa only [ite_eq_left h] using kernel_bound F hcap x y
  · simpa only [ite_eq_right h] using kernel_bound F hcap x y

#print axioms original_base_bound
end
end Zaremsky.PolarPhysical
