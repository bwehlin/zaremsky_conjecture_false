import ZaremskyQuarticChart

namespace Zaremsky.QuarticFlatCases
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.CubicContractions Zaremsky.CubicNormalForm Zaremsky.QuarticChart
open Zaremsky.AffineFibers Zaremsky.TwoFlatObstruction

abbrev Four := Bit×Trip
abbrev Seven := Bit×(Trip×Trip)
variable {F : Word → Int}

noncomputable section
local instance {U : Type} [AddCommGroup U] (M : V →+ U) : Fintype M.ker := Fintype.ofFinite _

private theorem cardFour : Nat.card Four = 16 := by
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_prod,ZMod.card]

private theorem cardSeven : Nat.card Seven = 128 := by
  rw [Nat.card_eq_fintype_card]
  simp [Fintype.card_prod,ZMod.card]

def append {C : Chart F} {U : Type} [AddCommGroup U] (A : C.H →+ U) : V →+ (Bit×U) :=
  ((AddMonoidHom.snd C.H Bit).prod (A.comp (AddMonoidHom.fst C.H Bit))).comp C.E.symm.toAddMonoidHom

theorem append_eval {C : Chart F} {U : Type} [AddCommGroup U] (A : C.H →+ U)
    (x : C.H) (s : Bit) : append A (C.E (x,s))=(s,A x) := by
  change ((C.E.symm (C.E (x,s))).2,A (C.E.symm (C.E (x,s))).1) = _
  rw [C.E.symm_apply_apply]

theorem append_surj {C : Chart F} {U : Type} [AddCommGroup U] (A : C.H →+ U)
    (h : Function.Surjective A) : Function.Surjective (append A) := by
  intro ⟨s,u⟩
  obtain ⟨x,hx⟩ := h u
  refine ⟨C.E (x,s),by rw [append_eval,hx]⟩

private theorem bitProduct (s a b c A B C : Bit) :
    (s,(a,b,c))=(1,(1-A,1-B,1-C)) ↔ s*((A+a)*(B+b)*(C+c))=1 := by
  revert s a b c A B C
  decide

theorem minimal_impossible (C : Chart F) (h0 : F FlatRemoval.origin=6)
    (hpos : ∀ x∈labels, 0≤walsh F x) (hpar : ∀ x∈labels, F x%2=w x%2)
    (hcap : ∀ a ∈ labels, -max (w a) (-w a) ≤ F a ∧ F a ≤ max (w a) (-w a))
    (hf : CubicWeightGap.Product C.q) : False := by
  classical
  obtain ⟨a,b,c,A,B,D,hs,hq⟩ := hf
  let M : V →+ Four := append (coords a b c)
  let U : Four := (1,(1-A,1-B,1-D))
  have hM : Function.Surjective M := append_surj _ hs
  obtain ⟨β,hβ⟩ := hM (M C.b+U)
  have hcard : Nat.card M.ker = 1024 := by
    have h := card_ker M hM; rw [cardFour] at h; omega
  have hdom (z : Word) (ha : z∈labels) : walsh (physical (fiber M β)) z ≤ walsh F z := by
    let l : Label := ⟨z,ha⟩
    change walsh (physical (fiber M β)) l.val ≤ walsh F l.val
    rw [raw_indicator _ 32 (by rw [← Nat.card_eq_fintype_card,hcard]; decide)]
    by_cases he : l ∈ points (fiber M β)
    · rw [ite_eq_left he]
      obtain ⟨v,hv⟩ := QuadraticMaskSpectrum.encode_surj l
      obtain ⟨⟨x,s⟩,hx⟩ := C.E.surjective (v-C.b)
      have hV : v=C.b+C.E (x,s) := by rw [hx,add_comm,sub_add_cancel]
      rw [← hv,mem_fiber,hV,map_add,hβ,add_right_inj] at he
      have he' : (s,(a x,b x,c x))=U := by
        change append (coords a b c) (C.E (x,s))=U at he
        rw [append_eval] at he
        exact he
      have H := (bitProduct s (a x) (b x) (c x) A B D).mp he'
      have hM := (C.hmask x s).trans (by rw [hq,H])
      rw [← hV,hv] at hM
      have ho := (ZMod.intCast_eq_intCast_iff' _ 1 2).mp hM
      have hp := hpos l.val l.property
      omega
    · rw [ite_eq_right he]
      exact hpos _ ha
  have h := RecoveryCandidate.dominated_flat_small (fiber M β) F h0 hpar hcap hdom
  rw [← Nat.card_eq_fintype_card,hcard] at h
  omega

private def proj₁ : Seven →+ Four :=
  (AddMonoidHom.fst Bit (Trip×Trip)).prod
    ((AddMonoidHom.fst Trip Trip).comp (AddMonoidHom.snd Bit (Trip×Trip)))
private def proj₂ : Seven →+ Four :=
  (AddMonoidHom.fst Bit (Trip×Trip)).prod
    ((AddMonoidHom.snd Trip Trip).comp (AddMonoidHom.snd Bit (Trip×Trip)))

private theorem both_proj (u v : Seven) : proj₁ u=proj₁ v ∧ proj₂ u=proj₂ v ↔ u=v :=
  ⟨fun h => Prod.ext (congrArg (fun p : Four => p.1) h.1)
    (Prod.ext (congrArg (fun p : Four => p.2) h.1) (congrArg (fun p : Four => p.2) h.2)), fun h => ⟨congrArg _ h,congrArg _ h⟩⟩

theorem disjoint_impossible (C : Chart F) (h0 : F FlatRemoval.origin=6)
    (hpos : ∀ x∈labels, 0≤walsh F x) (hpar : ∀ x∈labels, F x%2=w x%2)
    (hf : DisjointProducts C.q) : False := by
  classical
  obtain ⟨a,b,c,d,e,f,A,B,D,E,G,H,hs,hq⟩ := hf
  let M : V →+ Seven := append ((coords a b c).prod (coords d e f))
  let M₁ : V →+ Four := proj₁.comp M
  let M₂ : V →+ Four := proj₂.comp M
  let U : Seven := (1,((1-A,1-B,1-D),(1-E,1-G,1-H)))
  have hM : Function.Surjective M := append_surj _ hs
  obtain ⟨β,hβ⟩ := hM (M C.b+U)
  have h₁ : Function.Surjective M₁ := fun ⟨s,u⟩ => by
    obtain ⟨x,hx⟩ := hM (s,(u,0))
    exact ⟨x,congrArg proj₁ hx⟩
  have h₂ : Function.Surjective M₂ := fun ⟨s,v⟩ => by
    obtain ⟨x,hx⟩ := hM (s,(0,v))
    exact ⟨x,congrArg proj₂ hx⟩
  have hcard₁ : Nat.card M₁.ker = 1024 := by have h := card_ker M₁ h₁; rw [cardFour] at h; omega
  have hcard₂ : Nat.card M₂.ker = 1024 := by have h := card_ker M₂ h₂; rw [cardFour] at h; omega
  have hcard : Nat.card M.ker = 128 := by have h := card_ker M hM; rw [cardSeven] at h; omega
  have hI : points (fiber M₁ β) ∩ points (fiber M₂ β) = points (fiber M β) := by
    ext l
    obtain ⟨v,rfl⟩ := QuadraticMaskSpectrum.encode_surj l
    rw [Finset.mem_inter,mem_fiber,mem_fiber,mem_fiber]
    exact both_proj (M v) (M β)
  apply TwoFlatObstruction.impossible F (fiber M₁ β) (fiber M₂ β) 32 (by decide)
    (by rw [← Nat.card_eq_fintype_card,hcard₁]; decide)
    (by rw [← Nat.card_eq_fintype_card,hcard₂]; decide)
    (by rw [hI,card_fiber,hcard]; decide) h0 hpos hpar
  intro l hl
  obtain ⟨v,rfl⟩ := QuadraticMaskSpectrum.encode_surj l
  obtain ⟨⟨x,s⟩,hx⟩ := C.E.surjective (v-C.b)
  have hV : v=C.b+C.E (x,s) := by rw [hx,add_comm,sub_add_cancel]
  have hEval : M (C.E (x,s)) = (s,((a x,b x,c x),(d x,e x,f x))) :=
    append_eval _ _ _
  have hEq₁ : M₁ v=M₁ β ↔ (s,(a x,b x,c x)) = (1,(1-A,1-B,1-D)) := by
    change proj₁ (M v)=proj₁ (M β) ↔ _
    rw [hV,map_add,hβ,map_add,map_add,add_right_inj,hEval]
    rfl
  have hEq₂ : M₂ v=M₂ β ↔ (s,(d x,e x,f x)) = (1,(1-E,1-G,1-H)) := by
    change proj₂ (M v)=proj₂ (M β) ↔ _
    rw [hV,map_add,hβ,map_add,map_add,add_right_inj,hEval]
    rfl
  rw [mem_fiber,mem_fiber,hEq₁,hEq₂,bitProduct,bitProduct] at hl
  have hodd (a b : Bit) : (a=1 ↔ b≠1) → a+b=1 := by revert a b; decide
  have h := C.hmask x s
  rw [hq,mul_add,hodd _ _ hl,← hV] at h
  have ho := (ZMod.intCast_eq_intCast_iff' _ 1 2).mp h
  have hp := hpos _ (encode v).property
  omega

#print axioms minimal_impossible
#print axioms disjoint_impossible
end
end Zaremsky.QuarticFlatCases
