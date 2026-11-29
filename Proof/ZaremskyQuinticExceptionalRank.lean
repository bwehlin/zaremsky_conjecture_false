import ZaremskyCubicRadicalBound

namespace Zaremsky.QuinticExceptionalRank
open Zaremsky.AffineBaseline Zaremsky.QuadraticWeight Zaremsky.CubicSlices
open Zaremsky.TopDerivatives Zaremsky.VolumeForms

variable {W : Type*} [AddCommGroup W]

def radicalOf {n : Nat} (f : W → Bit) (x : W) : Prop :=
  ∀ (i : Fin n) (v : Fin n → W), v i=x → iter (List.ofFn v) f 0=0

private theorem horizontal {H : Type*} [AddCommGroup H] (q : H→Bit) (l : List H)
    (x : H) (t : Bit) :
    iter (l.map (fun x => (x,(0:Bit)))) (fun p : H×Bit => p.2*q p.1) (x,t)=t*iter l q x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,iter,d,Prod.mk_add_mk,add_zero,ih,mul_add]

private theorem vertical_top {H : Type*} [AddCommGroup H] (q : H→Bit)
    (hq : degree 3 q) (x y z a : H) (t : Bit) :
    iter [(a,t),(x,0),(y,0),(z,0)] (fun p : H×Bit => p.2*q p.1) 0 =
      t*CubicLeading.leading q x y z := by
  let l := [x,y,z]
  have hv (w : H) (s : Bit) := horizontal q l w s
  change iter ((a,t)::l.map (fun x => (x,0))) (fun p : H×Bit => p.2*q p.1) (0,0)=_
  simp only [iter,d,Prod.mk_add_mk,zero_add,hv,zero_mul,add_zero]
  have hh := iter_top_constant l q (show degree l.length q from hq) a 0
  rw [hh]
  rfl

theorem pull_top {H : Type*} [AddCommGroup H] {n : Nat}
    (E : H →+ W) (b : W) (f : W → Bit) (hf : degree n f) (v : Fin n→H) :
    iter (List.ofFn v) (fun x => f (b+E x)) 0=iter (List.ofFn (E ∘ v)) f 0 := by
  rw [iter_pull,List.map_ofFn]
  simp only [map_zero,add_zero]
  exact iter_top_constant _ f (by simpa only [List.length_ofFn] using hf) b 0

omit [AddCommGroup W] in
private theorem ofFn_four (a b c d : W) :
    List.ofFn (![a,b,c,d]:Fin 4→W)=[a,b,c,d] := by rfl

/-- A strict nonminimum quartic supported in a hyperplane has at most
six dimensions of top-form radical in a twelve-dimensional domain. -/
theorem small [Fintype W] [Module Bit W] (f : W→Bit) (hf : degree 4 f)
    (hW : Fintype.card W=4096) (hwt : 256<weight f ∧ weight f<512)
    (ℓ : W →+ Bit) (b : Bit) (hℓ : ℓ≠0) (hSupp : ∀ x,f x=1 → ℓ x=b)
    (S : AddSubgroup W) (hS : ∀ x∈S, radicalOf (n:=4) f x) : Nat.card S≤64 := by
  classical
  letI : Fintype ℓ.ker := Fintype.ofFinite _
  letI : Module Bit ℓ.ker := inferInstanceAs (Module Bit (CubicCoordinates.linearize ℓ.ker))
  obtain ⟨E,a,q,hq,hEq,hwtq⟩ := AffineSection.section_form 3 f hf ℓ b hℓ hSupp
  have hH : Fintype.card ℓ.ker=2048 := by
    have h := AffineSection.ker_half ℓ hℓ
    rw [Nat.card_eq_fintype_card,hW] at h
    omega
  let p (v : ℓ.ker×Bit) : Bit := v.2*q v.1
  have hp : (fun v => f (a+E.toAddMonoidHom v))=p := by
    funext x
    exact hEq x.1 x.2
  have hP (u : ℓ.ker×Bit) (hu : E u∈S) : radicalOf (n:=4) p u := by
    intro i v hv
    have h := hS (E u) hu i (E.toAddMonoidHom ∘ v) (by simp only [Function.comp_apply,AddEquiv.coe_toAddMonoidHom,hv])
    rw [←pull_top _ a f hf v,hp] at h
    exact h
  have hnon : ∃ x y z, CubicLeading.leading q x y z≠0 := by
    by_contra! hn
    have hh := CubicRadicalBound.small q hq hH (by rw [hwtq]; exact hwt) ⊤
      (fun x _ y z => hn x y z)
    rw [AddSubgroup.card_top,Nat.card_eq_fintype_card,hH] at hh
    omega
  obtain ⟨x,y,z,hn⟩ := hnon
  have hvertical (u : ℓ.ker×Bit) (hu : E u∈S) : u.2=0 := by
    have h := hP u hu 0 ![u,(x,0),(y,0),(z,0)] rfl
    rw [ofFn_four] at h
    obtain ⟨w,s⟩ := u
    change iter [(w,s),(x,0),(y,0),(z,0)] (fun p => p.2*q p.1) 0=0 at h
    rw [vertical_top q hq] at h
    exact (mul_eq_zero.mp h).resolve_right hn
  let N : ℓ.ker →+ W := E.toAddMonoidHom.comp (AddMonoidHom.inl ℓ.ker Bit)
  let S' := S.comap N
  have hS' (u : ℓ.ker) (hu : u∈S') (y z : ℓ.ker) : CubicLeading.leading q u y z=0 := by
    have he : E (u,0)∈S := hu
    have h := hP (u,0) he 1 ![((0:ℓ.ker),1),(u,0),(y,0),(z,0)] rfl
    rw [ofFn_four] at h
    change iter [((0:ℓ.ker),1),(u,0),(y,0),(z,0)] (fun p => p.2*q p.1) 0=0 at h
    rw [vertical_top q hq,one_mul] at h
    exact h
  have hSmall := CubicRadicalBound.small q hq hH (by rw [hwtq]; exact hwt) S' hS'
  let e : S' → S := fun x => ⟨N x.val,x.property⟩
  have he : Function.Bijective e := by
    constructor
    · intro x y he
      have hh := E.injective (congrArg Subtype.val he)
      exact Subtype.ext (congrArg Prod.fst hh)
    · intro x
      obtain ⟨⟨y,s⟩,hy⟩ := E.surjective x.val
      have hm : E (y,s)∈S := hy.symm ▸ x.property
      have hs : s=0 := hvertical (y,s) hm
      subst s
      exact ⟨⟨y,hm⟩,Subtype.ext hy⟩
  rw [←Nat.card_congr (Equiv.ofBijective e he)]
  exact hSmall

#print axioms small
end Zaremsky.QuinticExceptionalRank
