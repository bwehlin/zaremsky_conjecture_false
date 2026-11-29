import ZaremskyFlatTypeIncidence

namespace Zaremsky.FlatTypeRange
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatTypeCounts Zaremsky.FlatTypeIncidence Zaremsky.TernaryModel
open Zaremsky.FlatOutsideRecovery

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

omit [Module Bit G] [Fintype G] [DecidableEq G] in
private theorem extra_le (v : Index→G) (a : G) : extraBit v a≤1 := by
  classical
  unfold extraBit
  split <;> omega

private theorem occ_nonempty (M : Model G R) : (occupied M.v).Nonempty := by
  classical
  by_cases h : (occupied M.v).Nonempty
  · exact h
  exfalso
  have hz (i : Index) : M.v i=0 := by
    by_cases hu : M.v i=0
    · exact hu
    exact (h ⟨_,(occupied_mem _ _).mpr ⟨hu,i,rfl⟩⟩).elim
  have hS : Submodule.span Bit (Set.range M.v)≤⊥ :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; rw [hz]; exact Submodule.zero_mem _)
  rw [M.spans] at hS
  have H (x : G) : x=0 := by
    have h := hS (show x∈(⊤:Submodule Bit G) from trivial)
    simpa using h
  letI : Subsingleton G := ⟨fun x y=>(H x).trans (H y).symm⟩
  have hC : Fintype.card G≤1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have hh := M.countG
  omega

theorem ordinary_min (M : Model G R) (d : G) (hd : d∈occupied M.v) :
    8≤(ordinary M.v d).card+2*extraBit M.v d := by
  obtain ⟨h0,i,hi⟩ := (occupied_mem _ _).mp hd
  have hv : M.v i≠0 := hi.symm ▸ h0
  have h := endpoints M.v i hv
  have hp := (M.recover i hv).1
  rw [hi] at h
  omega

omit [Fintype G] in
private theorem ordinary_subset (v : Index→G) (d : G) :
    ordinary v d⊆(occupied v).erase d := by
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_erase.mpr ⟨?_,ha⟩
  intro he
  exact ((occupied_mem _ _).mp hb).1 (by rw [he,binary_add_self])

private theorem at_least_eight (M : Model G R) : 8≤(occupied M.v).card := by
  classical
  let O := occupied M.v
  by_cases hh : 8≤O.card
  · exact hh
  exfalso
  obtain ⟨d,hd⟩ := occ_nonempty M
  change d∈O at hd
  have hu (d : G) (hd : d∈O) : ordinary M.v d=O.erase d := by
    apply Finset.eq_of_subset_of_card_le (ordinary_subset M.v d)
    have h := ordinary_min M d hd
    have he := extra_le M.v d
    rw [Finset.card_erase_of_mem hd]
    omega
  have hO : O.card=7 := by
    have H := ordinary_min M d hd
    have he := extra_le M.v d
    rw [hu d hd,Finset.card_erase_of_mem hd] at H
    omega
  let C : AddSubgroup G := {
    carrier := {x | x=0 ∨ x∈O}
    zero_mem' := Or.inl rfl
    add_mem' := by
      intro x y hx hy
      change x=0 ∨ x∈O at hx
      change y=0 ∨ y∈O at hy
      change x+y=0 ∨ x+y∈O
      rcases hx with rfl|hx
      · rw [zero_add]
        exact hy
      rcases hy with rfl|hy
      · rw [add_zero]
        exact Or.inr hx
      by_cases he : x=y
      · exact Or.inl (by rw [he,binary_add_self])
      have h : x∈ordinary M.v y := by rw [hu y hy]; exact Finset.mem_erase.mpr ⟨he,hx⟩
      exact Or.inr (Finset.mem_filter.mp h).2
    neg_mem' := by
      intro x hx
      have H : -x=x := neg_eq_iff_add_eq_zero.mpr (binary_add_self x)
      rwa [H] }
  let S := CubicCoordinates.linearize C
  have hV : Submodule.span Bit (Set.range M.v)≤S := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    change M.v i=0 ∨ M.v i∈O
    by_cases h : M.v i=0
    · exact Or.inl h
    · exact Or.inr ((occupied_mem _ _).mpr ⟨h,i,rfl⟩))
  rw [M.spans] at hV
  have hAll : (Finset.univ:Finset G)⊆insert 0 O := by
    intro x hx
    have H : x∈S := hV (show x∈(⊤:Submodule Bit G) from trivial)
    exact Finset.mem_insert.mpr H
  have hCard := Finset.card_le_card hAll
  have h0 : (0:G)∉O := fun h=>((occupied_mem _ _).mp h).1 rfl
  rw [Finset.card_univ,M.countG,Finset.card_insert_of_notMem h0,hO] at hCard
  omega

private theorem at_least_twelve (M : Model G R) : 12≤(occupied M.v).card := by
  classical
  let O := occupied M.v
  let r := (missed M.v).card
  let m := O.card
  have h8 : 8≤m := at_least_eight M
  have ht : m+r=15 := total_types M.v M.countG
  by_cases h : 12≤m
  · exact h
  exfalso
  have hr : r=4 ∨ r=5 ∨ r=6 ∨ r=7 := by omega
  have H (d : G) (hd : d∈O) : 8+2*r≤14+(missing_hits M.v d).card+2*extraBit M.v d := by
    have h1 := ordinary_min M d hd
    have h2 := ordinary_size M.v d hd M.countG
    change (ordinary M.v d).card+2*r=14+(missing_hits M.v d).card at h2
    omega
  have hSum := Finset.sum_le_sum H
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hSum
  have hC : m*8+2*(m*r)≤m*14+r*(r-1)+2*r := by
    have he := sum_missed M.v
    have ht := sum_extras M.v M.countG
    change (∑ a∈O,(missing_hits M.v a).card)≤r*(r-1) at he
    change (∑ a∈O,extraBit M.v a)≤r at ht
    change m*8+2*(m*r)≤m*14+_+2*_ at hSum
    omega
  rcases hr with h|h|h|h <;> rw [h] at ht hC <;> norm_num at hC <;> omega

/-- The sum of all sixteen types is zero in the binary group. -/
theorem sum_all_zero (hG : Fintype.card G=16) : (∑ x : G,x)=0 := by
  classical
  by_cases h : (∑ x : G,x)=0
  · exact h
  exfalso
  obtain ⟨l,hl⟩ := ShortTrade.sep h
  rw [map_sum] at hl
  let f : G→+ (Unit→Bit) := {
    toFun := fun x _=>l x
    map_zero' := funext (fun _=>l.map_zero)
    map_add' := fun x y=>funext (fun _=>l.map_add x y) }
  have hw := ActiveSupport.total_weight f
  rw [hG] at hw
  have H (x : G) : QuadraticWeight.weight (f x)=if l x=1 then 1 else 0 := by
    by_cases h' : l x=1 <;> simp [QuadraticWeight.weight,f,h']
  have hh := Finset.card_le_univ (ActiveSupport.active f)
  have hU : Fintype.card Unit=1 := rfl
  have hCard : (∑ x : G,if l x=1 then 1 else (0:Nat))=0 ∨
      (∑ x : G,if l x=1 then 1 else (0:Nat))=8 := by
    have he : (ActiveSupport.active f).card=0 ∨ (ActiveSupport.active f).card=1 := by omega
    simp only [H] at hw
    rcases he with he|he <;> rw [he] at hw <;> omega
  have hcast : ((↑(∑ x : G,if l x=1 then 1 else (0:Nat))):Bit)=(∑ x,l x) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    rcases (by decide : ∀ z : Bit,z=0 ∨ z=1) (l x) with h|h <;> simp [h]
  rw [hl] at hcast
  rcases hCard with h|h <;> rw [h] at hcast
  · exact (by decide : (↑(0:Nat):Bit)≠1) hcast
  · exact (by decide : (↑(8:Nat):Bit)≠1) hcast

private theorem not_fourteen (M : Model G R) (hm : (occupied M.v).card=14) : False := by
  classical
  let O := occupied M.v
  let T := missed M.v
  have H := total_types M.v M.countG
  change O.card=14 at hm
  have ht : T.card=1 := by change O.card+T.card=15 at H; omega
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp ht
  have hl : t∈T := by rw [ht]; simp
  have ⟨ht0,htMiss⟩ := (missed_mem _ _).mp hl
  have hO : O=(Finset.univ.erase 0).erase t := by
    ext x
    have he : x∈T ↔ x=t := by simp [ht]
    by_cases hx : x=0
    · subst x; simp [O,occupied,ht0,Ne.symm ht0]
    have hh : x∈O ↔ x∉T := by simp [O,T,missed,hx]
    rw [hh,he]
    simp [hx]
  have hc : (∑ x∈O,x)=t := by
    have hz := sum_all_zero M.countG
    have he := Finset.sum_erase_add (Finset.univ:Finset G) id (Finset.mem_univ 0)
    simp only [id_eq,add_zero] at he
    rw [←he] at hz
    have he' := Finset.sum_erase_add (Finset.univ.erase 0 :Finset G) id
      (Finset.mem_erase.mpr ⟨ht0,Finset.mem_univ _⟩)
    simp only [id_eq] at he'
    rw [←hO,hz] at he'
    exact (by have H := congrArg (·+t) he'; change (∑ x∈O,x)+t+t=0+t at H; rwa [add_assoc,binary_add_self,add_zero,zero_add] at H)
  let S := {a // a∈O}
  have hr (x : S) : ∃ i, M.v i=x.val := ((occupied_mem _ _).mp x.property).2
  let u (x : S) : Index := (hr x).choose
  have huv (x : S) : M.v (u x)=x.val := (hr x).choose_spec
  have hu : Function.Injective u := fun a b h=>Subtype.ext ((huv a).symm.trans ((congrArg M.v h).trans (huv b)))
  let U := (Finset.univ:Finset S).image u
  have hU : U.card=14 := by rw [Finset.card_image_of_injective _ hu,Finset.card_univ,Fintype.card_coe]; exact hm
  have hS : (Finset.univ\U).card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),Finset.card_univ,show Fintype.card Index=15 by decide,hU]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hS
  have he : (∑ i∈U,M.v i)=t := by
    dsimp [U]
    rw [Finset.sum_image (fun a _ b _ h=>hu h)]
    simp only [huv]
    exact (Finset.sum_subtype O (fun _=>Iff.rfl) (fun x : G=>x)).symm.trans hc
  have he' := Finset.sum_sdiff (f:=M.v) (Finset.subset_univ U)
  rw [hj,Finset.sum_singleton,he,M.sum_v] at he'
  have hz : M.v j=t := by
    have H := congrArg (·+t) he'
    change M.v j+t+t=0+t at H
    rwa [add_assoc,binary_add_self,add_zero,zero_add] at H
  exact htMiss j hz

/-- The checked structural counting reduces any rank-four flat
to the two occupied-size regimes of the ternary graph proof. -/
theorem occupied_regimes (M : Model G R) : (occupied M.v).card=12 ∨ (occupied M.v).card=13 := by
  have h12 := at_least_twelve M
  have hc := total_types M.v M.countG
  have h14 := not_fourteen M
  have h15 : (occupied M.v).card≠15 := by
    intro hh
    obtain ⟨d,hd⟩ := occ_nonempty M
    obtain ⟨hd0,i,hi⟩ := (occupied_mem _ _).mp hd
    have hsize := ordinary_size M.v d hd M.countG
    have h := endpoints M.v i (hi.symm ▸ hd0)
    have he := (M.recover i (hi.symm ▸ hd0)).2
    rw [hi] at h
    omega
  by_cases h : (occupied M.v).card=14
  · exact (h14 h).elim
  · omega

#print axioms occupied_regimes
end Zaremsky.FlatTypeRange
