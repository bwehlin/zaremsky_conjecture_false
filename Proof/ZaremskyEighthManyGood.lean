import ZaremskyActivePairCoverage
import ZaremskyNoSaturation

namespace Zaremsky.EighthManyGood
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.DiagonalFour Zaremsky.TailContainer
open Zaremsky.RecoveryCandidate Zaremsky.EighthSignLaw Zaremsky.EighthPhysical
open Zaremsky.EighthEqualPairs Zaremsky.EighthAnnihilator Zaremsky.MaskProjection
open Zaremsky.ActiveSupport Zaremsky.ActivePairCoverage Zaremsky.EighthCoveredGap
open Zaremsky.QuadraticWeight Zaremsky.PhysicalSubsets

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

theorem non_good_pair_le (F : Word→Int) (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) (hdiv : ∀ a∈labels,walsh F a%2048=0)
    (i j : Index) (hij : i≠j) (hn : ¬(signLaw F h0 hp hc hpos hdiv).good i j) :
    (∑ a : Label,(EighthMask.counts F a:Int)*(rows F a i*rows F a j))≤24 := by
  classical
  let T := ({i,j}:Finset Index)
  let x := (encode (argument T)).val
  have hx : x∈labels := (encode (argument T)).property
  have hW : w x=5 := by
    unfold x
    rw [w_arg T,show T.card=2 from Finset.card_pair hij]
    decide
  have hBound := hc x hx
  have hEven := hp x hx
  rw [hW] at hBound hEven
  norm_num at hBound hEven
  have hNot : F x≠5 ∧ F x≠ -5 := by
    constructor <;> intro h
    · exact hn (signLaw_good F h0 hp hc hpos hdiv i j hij (Or.inl h))
    · exact hn (signLaw_good F h0 hp hc hpos hdiv i j hij (Or.inr h))
  have hH := moment F hpos hdiv T
  have hprod (a : Label) : (∏ k∈T,rows F a k)=rows F a i*rows F a j := Finset.prod_pair hij
  have hGain : (∏ k∈T,gain F k)=gain F i*gain F j := Finset.prod_pair hij
  rw [hGain] at hH
  simp only [hprod] at hH
  change _=gain F i*gain F j*8*F x at hH
  rcases gain_sign F hp hc i with h|h <;> rcases gain_sign F hp hc j with h'|h' <;>
    rw [h,h'] at hH <;> norm_num at hH <;> omega

/-- An eighth candidate cannot have a residual even code of dimension
at least six and at most two missing ambient dimensions. -/
theorem cannot_span_pairs (F : Word→Int) (a : V)
    (h0 : F FlatRemoval.origin=6)
    (hp : ∀ a∈labels,F a%2=w a%2)
    (hc : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (hpos : ∀ a∈labels,0≤walsh F a) (hdiv : ∀ a∈labels,walsh F a%2048=0)
    (hm : 0<residual F) (hm11 : residual F≤11)
    (hDim : 6≤Module.finrank Bit (annihilator F a))
    (hcodim : residual F≤Module.finrank Bit (annihilator F a)+2) : False := by
  classical
  let U := annihilator F a
  let : Fintype U := Fintype.ofFinite _
  let : Nonempty (Slots F) := Fintype.card_pos_iff.mp (by rw [slots_card]; exact hm)
  let f := physicalMap.comp U.subtype
  let g := (read F a).comp U.subtype
  let S := active f.toAddMonoidHom
  have hEven (u : U) : 2∣weight (g u) := by
    have h := twisted_value F (encode a) (encode u.val) h0 hpos hdiv (ann_agree F a u)
    have hW := read_weight F a u.val
    change weight (g u)=disagreement F (encode a) (encode u.val) at hW
    omega
  have hg : Function.Injective g := by
    intro x y h
    apply sub_eq_zero.mp
    apply Subtype.ext
    have hZ : g (x-y)=0 := (g.toAddMonoidHom.map_sub x y).trans (sub_eq_zero.mpr h)
    let u := x-y
    have hW := read_weight F a u.val
    change weight (g u)=disagreement F (encode a) (encode u.val) at hW
    rw [show g u=0 from hZ] at hW
    have hz : weight (0:Slots F→Bit)=0 := by simp [weight]
    rw [hz] at hW
    have hV := twisted_value F (encode a) (encode u.val) h0 hpos hdiv (ann_agree F a u)
    rw [←hW] at hV
    apply NoSaturation.origin_only F h0 hp hpos u.val
    rcases chi_cases (encode u.val).val (encode a).val with h|h <;> rw [h] at hV <;> omega
  have hCod : Fintype.card (Slots F)≤Module.finrank Bit ↥(LinearMap.range g)+2 := by
    rw [slots_card,LinearMap.finrank_range_of_inj hg]
    exact hcodim
  have hS := active_lower f (physicalMap_inj.comp Subtype.val_injective)
    (fun x=>physicalMap_even x.val) (show 0<Module.finrank Bit U by change 6≤Module.finrank Bit U at hDim; omega)
  let M := signLaw F h0 hp hc hpos hdiv
  have hCovered : S⊆covered M := by
    intro i hi
    obtain ⟨u,hu,hiu⟩ := covered_by_pairs f g hg (fun u=>even_charge F _ (hEven u))
      hCod i hi
    have hDis : disagreement F (encode a) (encode u.val)=2 :=
      (read_weight F a u.val).symm.trans hu
    have hF := twisted_value F (encode a) (encode u.val) h0 hpos hdiv (ann_agree F a u)
    rw [hDis] at hF
    have hVal : F (encode u.val).val=5 ∨ F (encode u.val).val= -5 := by
      rcases chi_cases (encode u.val).val (encode a).val with h|h <;> rw [h] at hF <;> omega
    have hB : weight (physicalMap u.val)≤2 :=
      (physicalMap_weight u.val).le.trans (NoSaturation.weight_le_two_of_five F u.val hc hVal)
    let T := Finset.univ.filter (fun j=>physicalMap u.val j=1)
    have hiT : i∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hiu⟩
    have hTpos := Finset.card_pos.mpr ⟨i,hiT⟩
    have he : T.card%2=0 := by
      change weight (physicalMap u.val)%2=0
      rw [physicalMap_weight,PolarPhysical.weight_eq,fullWeight]
      omega
    have hTcap : T.card≤2 := hB
    have hTc : T.card=2 := by omega
    obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i}:Finset Index).card<T.card by rw [Finset.card_singleton,hTc]; decide)
    have hij : i≠j := fun h=>hj' (Finset.mem_singleton.mpr h.symm)
    have hE : ({i,j}:Finset Index)=T := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        rw [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl
        · exact hiT
        · exact hj
      · rw [hTc,Finset.card_pair hij]
    have hx : u.val=argument ({i,j}:Finset Index) := by
      apply physicalMap_inj
      funext k
      have H := physical_arg ({i,j}:Finset Index) k
      rw [Finset.card_pair hij,show ((2:Nat):Bit)=0 by decide,zero_add,hE] at H
      change physicalMap _ k=_ at H
      rw [hE,H]
      by_cases h : k∈T
      · rw [ite_eq_left h]
        exact (Finset.mem_filter.mp h).2
      · rw [ite_eq_right h]
        exact (by decide : ∀ z : Bit,z≠1 → z=0) _
          (fun hh=>h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩))
    have H : F (encode (argument ({i,j}:Finset Index))).val=5 ∨
        F (encode (argument ({i,j}:Finset Index))).val= -5 := hx ▸ hVal
    exact (mem_covered M i).mpr ⟨j,signLaw_good F h0 hp hc hpos hdiv i j hij H⟩
  have hUp := at_most_six M (by decide) hm11 (non_good_pair_le F h0 hp hc hpos hdiv)
  have hCard := Finset.card_le_card hCovered
  change Module.finrank Bit U+1≤S.card at hS
  change 6≤Module.finrank Bit U at hDim
  omega

#print axioms cannot_span_pairs
end Zaremsky.EighthManyGood
