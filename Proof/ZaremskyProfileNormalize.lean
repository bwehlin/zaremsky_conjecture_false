import ZaremskyProfileBlocks

namespace Zaremsky.ProfileNormalize
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm
open Zaremsky.FlatProfile Zaremsky.FlatTypeCounts Zaremsky.FlatExtras Zaremsky.FlatCoordinates
open Zaremsky.TernaryModel Zaremsky.ProfileSound Zaremsky.ProfileBlocks Zaremsky.VolumeForms
open scoped BigOperators
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

/-- Exhaust the three orbits of the two- or three-element missing sets,
using ordinary changes of binary basis. -/
private theorem label_normal (M : Model G R)
    (n : (missed M.v).card=2 ∨ (missed M.v).card=3) :
    ∃ (mode : Mode) (e : G≃+Cube 4),
      ∀ a : D,a∈missing mode ↔ e.symm (FlatProfile.bits a)∈missed M.v := by
  classical
  let S := missed M.v
  have h0 {a : G} (h : a∈S) : a≠0 := ((missed_mem _ _).mp h).1
  rcases n with n|n
  · obtain ⟨a,b,hab,hS⟩ := Finset.card_eq_two.mp n
    change S={a,b} at hS
    have ha : a∈S := by rw [hS]; simp
    have hb : b∈S := by rw [hS]; simp
    obtain ⟨e,he,he'⟩ := normal_two M.countG (h0 ha) (h0 hb) hab
    refine ⟨.pair,e,?_⟩
    intro x
    have A : e.symm (FlatProfile.bits 1)=a := by rw [bits_one,←he,e.symm_apply_apply]
    have B : e.symm (FlatProfile.bits 2)=b := by rw [bits_two,←he',e.symm_apply_apply]
    change x∈missing .pair ↔ e.symm (FlatProfile.bits x)∈S
    have rep (i j : D) : e.symm (FlatProfile.bits i)=e.symm (FlatProfile.bits j) ↔ i=j :=
      e.symm.injective.eq_iff.trans bitsEquiv.injective.eq_iff
    simp [missing,hS,←A,←B,rep] 
  · obtain ⟨a,b,c,hab,hac,hbc,hS⟩ := Finset.card_eq_three.mp n
    change S={a,b,c} at hS
    have ha : a∈S := by rw [hS]; simp
    have hb : b∈S := by rw [hS]; simp
    have hc : c∈S := by rw [hS]; simp
    by_cases h : c=a+b
    · obtain ⟨e,he,he'⟩ := normal_two M.countG (h0 ha) (h0 hb) hab
      have A : e.symm (FlatProfile.bits 1)=a := by rw [bits_one,←he,e.symm_apply_apply]
      have B : e.symm (FlatProfile.bits 2)=b := by rw [bits_two,←he',e.symm_apply_apply]
      have C : e.symm (FlatProfile.bits 3)=c := by
        rw [←show (1:D)⊕₄2=3 by decide,bits_xor,map_add,A,B,h]
      refine ⟨.line,e,?_⟩
      intro x
      change x∈missing .line ↔ e.symm (FlatProfile.bits x)∈S
      have rep (i j : D) : e.symm (FlatProfile.bits i)=e.symm (FlatProfile.bits j) ↔ i=j :=
        e.symm.injective.eq_iff.trans bitsEquiv.injective.eq_iff
      simp [missing,hS,←A,←B,←C,rep]
    · obtain ⟨e,he,he',he''⟩ := normal_three M.countG (h0 ha) (h0 hb) (h0 hc) hab hac.symm hbc.symm h
      have A : e.symm (FlatProfile.bits 1)=a := by rw [bits_one,←he,e.symm_apply_apply]
      have B : e.symm (FlatProfile.bits 2)=b := by rw [bits_two,←he',e.symm_apply_apply]
      have C : e.symm (FlatProfile.bits 4)=c := by rw [bits_four,←he'',e.symm_apply_apply]
      refine ⟨.cube,e,?_⟩
      intro x
      change x∈missing .cube ↔ e.symm (FlatProfile.bits x)∈S
      have rep (i j : D) : e.symm (FlatProfile.bits i)=e.symm (FlatProfile.bits j) ↔ i=j :=
        e.symm.injective.eq_iff.trans bitsEquiv.injective.eq_iff
      simp [missing,hS,←A,←B,←C,rep]

private def missCode : Mode→D
  | .pair=>3
  | .line=>0
  | .cube=>7

private theorem missing_card (mode : Mode) : (missing mode).toFinset.card=(if mode=.pair then 2 else 3) := by
  cases mode <;> decide

omit [Module Bit G] [Fintype G] [DecidableEq G] in
private theorem missing_sum (e : D≃G) (he : ∀ a b,e (a⊕₄b)=e a+e b)
    (mode : Mode) : (∑ a∈(missing mode).toFinset,e a)=e (missCode mode) := by
  cases mode with
  | pair =>
    change (∑ a∈({1,2}:Finset D),e a)=e 3
    rw [Finset.sum_pair (by decide),←he]
    rfl
  | line =>
    change (∑ a∈({1,2,3}:Finset D),e a)=e 0
    rw [Finset.sum_insert (by decide),Finset.sum_pair (by decide),←he,←he]
    rfl
  | cube =>
    change (∑ a∈({1,2,4}:Finset D),e a)=e 7
    rw [Finset.sum_insert (by decide),Finset.sum_pair (by decide),←he,←he]
    rfl

omit [Fintype G] [DecidableEq G] in
private theorem extra_normal (e : D≃G) (he0 : e 0=0) (he : ∀ a b,e (a⊕₄b)=e a+e b)
    (mode : Mode) (E : Multiset G)
    (hC : E.card=(if mode=.pair then 2 else 3)) (hSum : E.sum=e (missCode mode)) :
    ∃ x y : D,E=((extraTypes mode x y).map e : List G) := by
  obtain ⟨l,hl⟩ := Quotient.exists_rep E
  subst E
  have hLen : l.length=(if mode=.pair then 2 else 3) := hC
  have hS : l.sum=e (missCode mode) := hSum
  rcases l with _|⟨u,l⟩
  · cases mode <;> simp at hLen
  rcases l with _|⟨v,l⟩
  · cases mode <;> simp at hLen
  let a := e.symm u
  let b := e.symm v
  have ha : e a=u := e.apply_symm_apply _
  have hb : e b=v := e.apply_symm_apply _
  cases mode with
  | pair =>
    have hl : l=[] := List.length_eq_zero_iff.mp (by simpa using hLen)
    subst l
    refine ⟨a,0,?_⟩
    have hs : u+v=e 3 := by simpa [missCode] using hS
    have hv : v=e (a⊕₄3) := by
      rw [he,ha,←hs,←add_assoc,binary_add_self,zero_add]
    change (↑([u,v]:List G):Multiset G)=↑((extraTypes .pair a 0).map e)
    simp [extraTypes,ha,←hv]
  | line =>
    rcases l with _|⟨w,l⟩
    · simp at hLen
    have hl : l=[] := List.length_eq_zero_iff.mp (by simpa using hLen)
    subst l
    refine ⟨a,b,?_⟩
    have hs : u+v+w=0 := by simpa [missCode,he0,add_assoc] using hS
    have hw : w=e (a⊕₄b) := by
      rw [he,ha,hb]
      exact (eq_neg_of_add_eq_zero_right hs).trans (neg_eq_iff_add_eq_zero.mpr (binary_add_self _))
    change (↑([u,v,w]:List G):Multiset G)=↑((extraTypes .line a b).map e)
    simp [extraTypes,ha,hb,←hw]
  | cube =>
    rcases l with _|⟨w,l⟩
    · simp at hLen
    have hl : l=[] := List.length_eq_zero_iff.mp (by simpa using hLen)
    subst l
    refine ⟨a,b,?_⟩
    have hs : u+v+w=e 7 := by simpa [missCode,add_assoc] using hS
    have hw : w=e (a⊕₄b⊕₄7) := by
      rw [he,he,ha,hb,←hs,←add_assoc,binary_add_self,zero_add]
    change (↑([u,v,w]:List G):Multiset G)=↑((extraTypes .cube a b).map e)
    simp [extraTypes,ha,hb,←hw]

/-- Actual flat data yield one of the normalized profiles. -/
theorem normalized (M : Model G R) :
    ∃ mode x y, valid mode x y ∧ Nonempty (Link M mode (mult mode x y)) := by
  classical
  have hR := FlatTypeIncidence.total_types M.v M.countG
  have hReg := FlatTypeRange.occupied_regimes M
  have hR' : (missed M.v).card=2 ∨ (missed M.v).card=3 := by omega
  obtain ⟨mode,E,hE⟩ := label_normal M hR'
  let e := bitsEquiv.trans E.symm.toEquiv
  have he0 : e 0=0 := by change E.symm (FlatProfile.bits 0)=0; rw [bits_zero,map_zero]
  have he (a b : D) : e (a⊕₄b)=e a+e b := by
    change E.symm (FlatProfile.bits (a⊕₄b))=_
    rw [bits_xor,map_add]; rfl
  have hSet : (missing mode).toFinset.map e.toEmbedding=missed M.v := by
    ext g
    obtain ⟨z,rfl⟩ := e.surjective g
    simp only [Finset.mem_map,Equiv.toEmbedding_apply, List.mem_toFinset, e.injective.eq_iff,
      exists_eq_right]
    exact hE z
  have hSize : (missed M.v).card=(if mode=.pair then 2 else 3) := by
    rw [←hSet,Finset.card_map,missing_card]
  have hSum : (∑ a∈missed M.v,a)=e (missCode mode) := by
    rw [←hSet,Finset.sum_map]
    exact missing_sum e he mode
  obtain ⟨Q,hQ,hSQ,hmult⟩ := exists_extras M
  have hQE : Q.card=(if mode=.pair then 2 else 3) := by omega
  rw [hSum] at hSQ
  obtain ⟨x,y,hxy⟩ := extra_normal e he0 he mode Q hQE hSQ
  have hOcc (a : D) : e a∈occupied M.v ↔ ¬(a=0 ∨ a∈missing mode) := by
    rw [not_or]
    have h : e a=0 ↔ a=0 := ⟨fun h=>e.injective (h.trans he0.symm),fun h=>h.symm ▸ he0⟩
    rw [hE a,occupied_mem]
    rw [←h]
    constructor
    · rintro ⟨hn,i,hi⟩
      exact ⟨hn,fun hz=>((missed_mem _ _).mp hz).2 i hi⟩
    · rintro ⟨hn,hm⟩
      refine ⟨hn,?_⟩
      by_contra hh
      exact hm ((missed_mem _ _).mpr ⟨hn,fun i hi=>hh ⟨i,hi⟩⟩)
  have hCount (a : D) : Q.count (e a)=(extraTypes mode x y).count a := by
    rw [hxy,Multiset.coe_count]
    induction extraTypes mode x y with
    | nil=>rfl
    | cons u l ih=>simp [List.count_cons,e.injective.eq_iff,ih]
  let L : Link M mode (mult mode x y) := {
    e := e
    zero := he0
    add := he
    miss := hE
    count := fun a=>by
      rw [hmult,hCount,mult]
      by_cases hb : a=0 ∨ a∈missing mode
      · have hn : e a∉occupied M.v := fun ho=>((hOcc a).mp ho) hb
        simp [hb,hn]
      · simp [hb,(hOcc a).mpr hb] }
  refine ⟨mode,x,y,⟨?_,?_⟩,⟨L⟩⟩
  · rw [List.all_eq_true]
    intro a ha
    have hn : a∉missing mode := by
      intro hmiss
      have hmiss' := (missed_mem _ _).mp ((L.miss a).mp hmiss)
      have hz : ¬0<multiplicity M.v (e a) := by
        intro ho
        obtain ⟨j,hj⟩ := (multiplicity_positive _ _).mp ho
        exact hmiss'.2 j hj
      have hZ : multiplicity M.v (e a)=0 := by omega
      rw [L.count] at hZ
      have cp := List.count_pos_iff.mpr ha
      change _+_ = 0 at hZ
      omega
    exact (by rwa [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] : (!(missing mode).contains a)=true)
  · intro _ d hd h
    exact recovery_upper L d hd h

#print axioms normalized
end Zaremsky.ProfileNormalize
