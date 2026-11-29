import ZaremskyExcludeEight
import ZaremskyStrongTail

namespace Zaremsky.IntermediateMasks
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.TailContainer Zaremsky.CubicSlices

/-- For least denominators 32, 64 and 128, the odd mask is subject to
the strict low-weight classification, not just the minimum bound. -/
theorem low_weight_step (F : Word→Int) (d : Nat) (hd : 5≤d ∧ d≤7)
    (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a)
    (hdiv : ∀ a∈labels,walsh F a%((2:Int)^(14-d))=0) :
    (∀ a∈labels,walsh F a%(2*(2:Int)^(14-d))=0) ∨
     (degree (13-d) (fun v : V => ((walsh F (encode v).val/((2:Int)^(14-d)) : Int):Bit)) ∧
      2^(d+1)≤(Finset.univ.filter (fun a : Label => (walsh F a.val/((2:Int)^(14-d)))%2=1)).card ∧
      (Finset.univ.filter (fun a : Label => (walsh F a.val/((2:Int)^(14-d)))%2=1)).card<2^(d+2)) := by
  let k := (2:Int)^(14-d)
  let b (a : Word) := walsh F a/k
  have hd' : d=5 ∨ d=6 ∨ d=7 := by omega
  have hk : 0<k ∧ k≤512 := by
    rcases hd' with he|he|he <;> dsimp [k] <;> rw [he] <;> decide
  have hscale (a : Word) (ha : a∈labels) : walsh F a=k*b a := by
    have h := hdiv a ha
    change walsh F a%k=0 at h
    have he := Int.emod_add_mul_ediv (walsh F a) k
    change walsh F a%k+k*b a=walsh F a at he
    omega
  by_cases hodd : ∃ a∈labels,b a%2=1
  · right
    refine ⟨TriangularDegree.denominator_degree d (by omega) (by omega) F b hpar hscale,?_,?_⟩
    · change 2^(d+1)≤(Finset.univ.filter (fun a : Label => b a.val%2=1)).card
      rw [DenominatorEleven.filter_count b]
      exact denominator_minweight d (by omega) (by omega) F b hpar hscale hodd
    · have h := StrongTail.odd_mask_mass_lt_four F (fun a : Label => b a.val) k hk.1 hk.2
          h0 hpar hcap hpos (fun a => hscale a.val a.property)
      let s := (Finset.univ.filter (fun a : Label => b a.val%2=1)).card
      change k*(s:Int)<65536 at h
      change s<2^(d+2)
      have hk' : (d=5 → k=512) ∧ (d=6 → k=256) ∧ (d=7 → k=128) := by
        refine ⟨?_,?_,?_⟩ <;> intro h <;> dsimp [k] <;> rw [h] <;> decide
      rcases hd' with hd5|hd6|hd7
      · rw [hk'.1 hd5] at h
        rw [hd5]
        norm_num
        omega
      · rw [hk'.2.1 hd6] at h
        rw [hd6]
        norm_num
        omega
      · rw [hk'.2.2 hd7] at h
        rw [hd7]
        norm_num
        omega
  · left
    intro a ha
    have hb : b a%2≠1 := fun h => hodd ⟨a,ha,h⟩
    have he : 0≤b a := Int.ediv_nonneg (hpos _ ha) hk.1.le
    change walsh F a%(2*k)=0
    rw [hscale a ha,show b a=2*(b a/2) by omega]
    rw [show k * (2*(b a/2))=(2*k)*(b a/2) by ring,Int.mul_emod_right]

/-- After denominator 256 is excluded, the next mask is sextic
with at least 256 and fewer than 512 points. -/
theorem candidate_sextic (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) :
    (∀ a∈labels,walsh F a%256=0) ∨
      (degree 6 (fun v : V => ((walsh F (encode v).val/128 : Int):Bit)) ∧
      256≤(Finset.univ.filter (fun a : Label => (walsh F a.val/128)%2=1)).card ∧
      (Finset.univ.filter (fun a : Label => (walsh F a.val/128)%2=1)).card<512) :=
  low_weight_step F 7 (by decide) h0 hpar hcap hpos
    (ExcludeEight.candidate_raw_divisible_one_twenty_eight F h0 hpar hcap hpos)

#print axioms low_weight_step
#print axioms candidate_sextic
end Zaremsky.IntermediateMasks
