import ZaremskyStrongTailScalars
import ZaremskyStrongSquare

namespace Zaremsky.StrongTail
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.TailContainer Zaremsky.TailProjection

theorem odd_mask_mass_lt_four (f : Word → Int) (rawCount : Label → Int)
    (k : Int) (hk : 0 < k) (hk' : k ≤ 512)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ f a ∧ f a ≤ max (w a) (-w a))
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hscale : ∀ a : Label, walsh f a.val = k * rawCount a) :
    k * ((Finset.univ.filter (fun a => rawCount a % 2 = 1)).card : Int) < 65536 := by
  classical
  let r (a : Label) : Prop := rawCount a % 2 = 1
  let a : ℚ := (k : ℚ) / 16384
  let ν (x : Label) : ℚ := (walsh f x.val : ℚ) / 16384
  let z (x : Label) : ℚ := ν x - (if r x then a else 0)
  let : DecidablePred r := fun _ => inferInstance
  have hkQ : (0:ℚ) < k := by exact_mod_cast hk
  have ha : 0 ≤ a := by dsimp [a]; exact div_nonneg hkQ.le (by decide)
  have ha' : a ≤ 1 / 32 := by
    have h : (k : ℚ) ≤ 512 := by exact_mod_cast hk'
    dsimp only [a]
    linarith
  have hν (x : Label) : ν x = a * (rawCount x : ℚ) := by
    simp only [ν,a,hscale,Int.cast_mul]
    ring
  have hz (x : Label) : 0 ≤ z x := by
    have h := hpos x.val x.property
    rw [hscale] at h
    have hn : 0 ≤ rawCount x := nonneg_of_mul_nonneg_right h hk
    have hN : (0:ℚ) ≤ rawCount x := by exact_mod_cast hn
    by_cases he : r x
    · have hp : rawCount x % 2 = 1 := he
      have hs : (1:ℚ) ≤ rawCount x := by exact_mod_cast (show 1 ≤ rawCount x by omega)
      simp only [z,hν,ite_eq_left he]
      have hh := mul_le_mul_of_nonneg_left hs ha
      linarith
    · simp only [z,hν,ite_eq_right he,sub_zero]
      exact mul_nonneg ha hN
  have hE (x : Label) : (if r x then a else 0) + z x = ν x := by simp [z]
  have hMass : (∑ x : Label, ν x) = 6 := by
    have h := total_raw_mass_diagonal f
    change S labels (walsh f) = 16384 * f FlatRemoval.origin at h
    rw [h0] at h
    have hh : (∑ x : Label, walsh f x.val) = 98304 := by
      rw [sum_labels (walsh f)]
      exact h
    simp only [ν,div_eq_mul_inv,← Finset.sum_mul,← Int.cast_sum,hh]
    norm_num
  let R (x : Label) := if r x then a else 0
  let all : Finset Label := Finset.univ
  have hAll : all.card = 16384 := by simp [all,nat_card_label]
  obtain ⟨top,htop,hcard,hsort⟩ := TailScalar.choose_large all z 11 (by omega)
  obtain ⟨out,hdis,hTail⟩ := container_tail_raw f hpar top hcard
  let rest := all \ top
  have hOut : out ⊆ rest := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => Finset.disjoint_left.mp hdis hh hx⟩
  have hRest : rest.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (all \ top).card
    rw [Finset.card_sdiff_of_subset htop,hAll,hcard]
    decide
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image rest z hRest
  have hj' : j ∉ top := (Finset.mem_sdiff.mp hj).2
  let t := z j
  have hLo (i : Label) (hi : i∈top) : t≤z i := hsort i hi j (Finset.mem_sdiff.mp hj).1 hj'
  have hStrong := StrongSquare.original_square f h0 hpar hcap hpos
  rw [StrongSquare.coeff_square] at hStrong
  have hZ : (25:ℚ)/32 < ∑ i ∈ all, (R i+z i)^2 := by
    rw [show (25:ℚ)/32=200/256 by norm_num]
    simp only [R,hE,ν,all,div_pow]
    simp only [div_eq_mul_inv,← Finset.sum_mul,← Int.cast_pow,← Int.cast_sum]
    simpa only [div_eq_mul_inv] using hStrong
  have hOutLo : (15:ℚ)/64 ≤ ∑ i∈out,(R i+z i)^2 := by
    simp only [R,hE,ν,div_pow]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    have hh : (62914560:ℚ) ≤ ∑ x ∈ out, (walsh f x.val : ℚ)^2 := by exact_mod_cast hTail
    norm_num only [show (16384:ℚ)^2 = 268435456 by norm_num]
    linear_combination hh / 268435456
  have hR (x : Label) (_ : x∈all) : 0≤R x ∧ R x≤a ∧ R x^2=a*R x := by
    unfold R
    split <;> simp [ha,pow_two]
  have hMass' : (∑ x ∈ all, (R x+z x))=6 := by simp only [R,all,hE,hMass]
  have hM : 2 < ∑ x ∈ all, z x := by
    apply lt_of_not_ge
    intro h
    have hts : t≤1/6 := by
      have hd := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset (Finset.mem_sdiff.mp hj).1 htop) (fun x _ _ => hz x)
      rw [Finset.sum_insert hj'] at hd
      have htop := Finset.sum_le_sum (s:=top) (fun i hi => hLo i hi)
      simp only [Finset.sum_const,hcard,nsmul_eq_mul] at htop
      change t+_≤_ at hd
      norm_num at htop
      have hT : 12*t≤2 := calc
        12*t=t+11*t := by ring
        _≤t+∑ i∈top,z i := by linarith
        _≤∑ i∈all,z i := hd
        _≤2 := h
      calc
        t≤(2:ℚ)/12 := (le_div_iff₀ (by norm_num)).mpr (by simpa only [mul_comm] using hT)
        _=1/6 := by norm_num
    exact StrongTailScalars.impossible all top out R z a t ⟨ha,ha'⟩ ⟨hz j,hts⟩ htop hOut hcard
      hR (fun x _ => hz x) hLo hmax hMass' h hZ hOutLo
  have H : (∑ x ∈ all, R x)<4 := by
    rw [Finset.sum_add_distrib] at hMass'
    linarith only [hMass',hM]
  change (∑ x : Label, if r x then a else 0)<4 at H
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at H
  have h : (↑((Finset.univ.filter r).card) : ℚ) * (k : ℚ) < 65536 := by
    change (↑((Finset.univ.filter r).card) : ℚ) * ((k : ℚ)/16384) < 4 at H
    linarith
  rw [mul_comm] at h
  exact_mod_cast h

#print axioms odd_mask_mass_lt_four
end Zaremsky.StrongTail
