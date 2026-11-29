import ZaremskyCubicComplete
import ZaremskyAffineFibers

namespace Zaremsky.CubicFlatExclude
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline
open Zaremsky.TailContainer Zaremsky.AffineFibers Zaremsky.TwoFlatObstruction

abbrev Triple := Bit × (Bit × Bit)
abbrev Six := Triple × Triple

variable {W : Type*} [AddCommGroup W]

def six (a b c d : W →+ Bit) (l m r u : Bit) : (W × (Bit × Bit)) →+ Six :=
  { toFun := fun p => ((p.2.1,(a p.1+l*p.2.2,b p.1+m*p.2.2)),
      (p.2.2,(c p.1+r*p.2.1,d p.1+u*p.2.1)))
    map_zero' := by simp
    map_add' := by
      rintro ⟨x,s,t⟩ ⟨y,s',t'⟩
      apply Prod.ext <;> apply Prod.ext
      · rfl
      · apply Prod.ext
        · change a (x+y)+l*(t+t') = (a x+l*t)+(a y+l*t')
          simp only [map_add]; ring
        · change b (x+y)+m*(t+t') = (b x+m*t)+(b y+m*t')
          simp only [map_add]; ring
      · rfl
      · apply Prod.ext
        · change c (x+y)+r*(s+s') = (c x+r*s)+(c y+r*s')
          simp only [map_add]; ring
        · change d (x+y)+u*(s+s') = (d x+u*s)+(d y+u*s')
          simp only [map_add]; ring }

theorem six_surj (a b c d : W →+ Bit) (l m r u : Bit)
    (h : Function.Surjective (CubicIndependent.coords a b c d)) :
    Function.Surjective (six a b c d l m r u) := by
  rintro ⟨⟨s,a',b'⟩,⟨t,c',d'⟩⟩
  obtain ⟨x,hx⟩ := h ((a'-l*t,b'-m*t),(c'-r*s,d'-u*s))
  refine ⟨(x,(s,t)),?_⟩
  have ha : a x = a'-l*t := congrArg (fun v : CubicIndependent.Four => v.1.1) hx
  have hb : b x = b'-m*t := congrArg (fun v : CubicIndependent.Four => v.1.2) hx
  have hc : c x = c'-r*s := congrArg (fun v : CubicIndependent.Four => v.2.1) hx
  have hd : d x = d'-u*s := congrArg (fun v : CubicIndependent.Four => v.2.2) hx
  change ((s,(a x+l*t,b x+m*t)),(t,(c x+r*s,d x+u*s))) =
    ((s,(a',b')),(t,(c',d')))
  rw [ha,hb,hc,hd,sub_add_cancel,sub_add_cancel,sub_add_cancel,sub_add_cancel]

variable {U : Type*} [AddCommGroup U]
noncomputable section
local instance (M : V →+ U) : Fintype M.ker := Fintype.ofFinite _

/-- The checked normal form is incompatible with the original Fourier
hypotheses. This applies to any translated additive coordinate chart
on the actual fourteen-dimensional frequency group. -/
theorem impossible_form (F : Word → Int)
    (h0 : F FlatRemoval.origin = 6) (hp : ∀ a ∈ labels, 0 ≤ walsh F a)
    (hpar : ∀ a ∈ labels, F a % 2 = w a % 2)
    (b₀ : V) (e : W × (Bit × Bit) ≃+ V)
    (a b c d : W →+ Bit) (A B C D l m r u : Bit)
    (h : Function.Surjective (CubicIndependent.coords a b c d))
    (hmask : ∀ x s t,
      ((walsh F (encode (b₀+e (x,(s,t)))).val / 16 : Int) : Bit) =
        s*(A+a x+l*t)*(B+b x+m*t)+t*(C+c x+r*s)*(D+d x+u*s)) :
    False := by
  classical
  let L := six a b c d l m r u
  let M := L.comp e.symm.toAddMonoidHom
  let M₁ := (AddMonoidHom.fst Triple Triple).comp M
  let M₂ := (AddMonoidHom.snd Triple Triple).comp M
  let target : Six := ((1,1-A,1-B),(1,1-C,1-D))
  have hs : Function.Surjective M := (six_surj a b c d l m r u h).comp e.symm.surjective
  obtain ⟨β,hβ⟩ := hs (M b₀+target)
  have h1 : Function.Surjective M₁ := fun y => by
    obtain ⟨x,hx⟩ := hs (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have h2 : Function.Surjective M₂ := fun y => by
    obtain ⟨x,hx⟩ := hs (0,y)
    exact ⟨x,congrArg Prod.snd hx⟩
  have hc3 : Nat.card Triple = 8 := by
    rw [Nat.card_eq_fintype_card]
    simp [Fintype.card_prod,ZMod.card]
  have hc6 : Nat.card Six = 64 := by rw [Nat.card_prod,hc3]
  have hcard₁ : Nat.card M₁.ker = 2048 := by
    have H := card_ker M₁ h1
    rw [hc3] at H
    omega
  have hcard₂ : Nat.card M₂.ker = 2048 := by
    have H := card_ker M₂ h2
    rw [hc3] at H
    omega
  have hcard : Nat.card M.ker = 256 := by
    have H := card_ker M hs
    rw [hc6] at H
    omega
  let F₁ := fiber M₁ β
  let F₂ := fiber M₂ β
  apply TwoFlatObstruction.impossible F F₁ F₂ 16 (by decide)
    (by rw [← Nat.card_eq_fintype_card,hcard₁]; decide)
    (by rw [← Nat.card_eq_fintype_card,hcard₂]; decide)
    (by change 2*16*((points (fiber M₁ β) ∩ points (fiber M₂ β)).card : Int) ≤ 8192
        rw [fiber_inter M β,card_fiber,hcard]; decide)
    h0 hp hpar
  intro i hi
  obtain ⟨v₀,rfl⟩ := Zaremsky.QuadraticMaskSpectrum.encode_surj i
  obtain ⟨⟨x,s,t⟩,hv⟩ := e.surjective (v₀-b₀)
  have hx : v₀=b₀+e (x,(s,t)) := by rw [hv,add_comm,sub_add_cancel]
  have hV : M v₀ = M b₀ + L (x,(s,t)) := by
    rw [hx,map_add]
    change M b₀+L (e.symm (e (x,(s,t)))) = _
    rw [e.symm_apply_apply]
  have e₁ : encode v₀ ∈ points F₁ ↔ (s,(a x+l*t,b x+m*t)) = target.1 := by
    change encode v₀ ∈ points (fiber M₁ β) ↔ _
    rw [mem_fiber]
    change (M v₀).1=(M β).1 ↔ _
    rw [hV,hβ]
    change (M b₀).1+(s,(a x+l*t,b x+m*t)) = (M b₀).1+target.1 ↔ _
    exact add_right_inj _
  have e₂ : encode v₀ ∈ points F₂ ↔ (t,(c x+r*s,d x+u*s)) = target.2 := by
    change encode v₀ ∈ points (fiber M₂ β) ↔ _
    rw [mem_fiber]
    change (M v₀).2=(M β).2 ↔ _
    rw [hV,hβ]
    change (M b₀).2+(t,(c x+r*s,d x+u*s)) = (M b₀).2+target.2 ↔ _
    exact add_right_inj _
  rw [e₁,e₂] at hi
  have bit_eval (s p q A B : Bit) :
      s*(A+p)*(B+q)=1 ↔ (s,(p,q))=(1,1-A,1-B) := by
    revert s p q A B
    decide
  have hc₁ : s*(A+a x+l*t)*(B+b x+m*t)=1 ↔
      (s,(a x+l*t,b x+m*t))=target.1 := by
    simpa only [add_assoc] using bit_eval s (a x+l*t) (b x+m*t) A B
  have hc₂ : t*(C+c x+r*s)*(D+d x+u*s)=1 ↔
      (t,(c x+r*s,d x+u*s))=target.2 := by
    simpa only [add_assoc] using bit_eval t (c x+r*s) (d x+u*s) C D
  rw [← hc₁,← hc₂] at hi
  have hb (i j : Bit) : (i=1 ↔ j≠1) → i+j=1 := by revert i j; decide
  have hV' := (hmask x s t).trans (hb _ _ hi)
  rw [← hx] at hV'
  have hodd : (walsh F (encode v₀).val / 16) % 2 = 1 :=
    (ZMod.intCast_eq_intCast_iff' _ 1 2).mp hV'
  have hpn := hp _ (encode v₀).property
  omega

#print axioms impossible_form
end
end Zaremsky.CubicFlatExclude
