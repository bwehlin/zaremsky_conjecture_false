import ZaremskyCubicIndependent

namespace Zaremsky.CubicComplete
open scoped BigOperators
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight Zaremsky.AffineBaseline
open Zaremsky.QuadraticWalsh Zaremsky.QuadraticPolar Zaremsky.CubicIndependent

variable {W : Type*} [AddCommGroup W] [Fintype W]

omit [Fintype W] in
private theorem linear_factors (a b c d L : W →+ Bit) (h : Function.Surjective (coords a b c d))
    (hk : ∀ x ∈ (coords a b c d).ker, L x = 0) :
    ∃ i j k l : Bit, ∀ x, L x = i*a x+j*b x+k*c x+l*d x := by
  let M := coords a b c d
  obtain ⟨u,hu⟩ := h ((1,0),(0,0))
  obtain ⟨v,hv⟩ := h ((0,1),(0,0))
  obtain ⟨w,hw⟩ := h ((0,0),(1,0))
  obtain ⟨z,hz⟩ := h ((0,0),(0,1))
  have hb (t : Bit) : t=0 ∨ t=1 := by revert t; decide
  let sel (t : Bit) (x : W) : W := if t=0 then 0 else x
  have hL (t : Bit) (x : W) : L (sel t x) = L x * t := by
    rcases hb t with rfl | rfl <;> simp [sel,show (1:Bit) ≠ 0 by decide]
  have hM (t : Bit) (x : W) : M (sel t x) =
      ((t*(M x).1.1,t*(M x).1.2),(t*(M x).2.1,t*(M x).2.2)) := by
    rcases hb t with rfl | rfl
    · change M 0 = _
      rw [map_zero]
      simp
      rfl
    · simp [sel,show (1:Bit) ≠ 0 by decide]
  refine ⟨L u,L v,L w,L z,fun x => ?_⟩
  let y := sel (a x) u + sel (b x) v + sel (c x) w + sel (d x) z
  have hy : M y = M x := by
    change M (sel (a x) u + sel (b x) v + sel (c x) w + sel (d x) z) = _
    have Hu : M u = ((1,0),(0,0)) := hu
    have Hv : M v = ((0,1),(0,0)) := hv
    have Hw : M w = ((0,0),(1,0)) := hw
    have Hz : M z = ((0,0),(0,1)) := hz
    simp only [map_add,hM,Hu,Hv,Hw,Hz,Prod.fst,Prod.snd,
      mul_one,mul_zero,Prod.mk_add_mk,zero_add,add_zero]
    rfl
  have hker : x-y ∈ M.ker := by
    change M (x-y) = 0
    rw [map_sub,hy,sub_self]
  have he := hk _ hker
  rw [map_sub,sub_eq_zero] at he
  rw [he]
  simp only [y,map_add,hL]

private theorem sum_surj {U : Type*} [AddCommGroup U] [Fintype U]
    (M : W →+ U) (hM : Function.Surjective M) (f : U → Int) :
    (∑ x, f (M x)) = (Nat.card M.ker : Int) * ∑ u, f u := by
  classical
  choose lift hlift using hM
  let E : W ≃ M.ker × U :=
    { toFun := fun x => (⟨x-lift (M x),by change M (x-lift (M x))=0; rw [map_sub,hlift,sub_self]⟩,M x)
      invFun := fun p => p.1.val+lift p.2
      left_inv := by
        intro x
        change x-lift (M x)+lift (M x) = x
        exact sub_add_cancel _ _
      right_inv := by
        intro p
        have hp : M p.1.val = 0 := p.1.property
        have he : M (p.1.val+lift p.2) = p.2 := by rw [map_add,hp,hlift,zero_add]
        apply Prod.ext
        · apply Subtype.ext
          change p.1.val+lift p.2-lift (M (p.1.val+lift p.2)) = p.1.val
          rw [he,add_sub_cancel_right]
        · exact he }
  letI : Fintype M.ker := Fintype.ofFinite _
  rw [Fintype.sum_equiv E (fun x => f (M x)) (fun p => f p.2) (fun _ => rfl)]
  rw [Fintype.sum_prod_type,Nat.card_eq_fintype_card]
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

/-- The completed quadratic on four independent affine coordinates
has positive bias precisely when the remaining constant vanishes. -/
theorem completion_constant (a b c d : W →+ Bit) (h : Function.Surjective (coords a b c d))
    (A B C D e : Bit) (hp : 0 < transform
      (fun x => (A+a x)*(B+b x)+(C+c x)*(D+d x)+e) 0) :
    e=0 := by
  classical
  let M := coords a b c d
  let F (v : Four) : Int := phase ((A+v.1.1)*(B+v.1.2)+(C+v.2.1)*(D+v.2.2)+e)
  change 0 < ∑ x, phase (((A+a x)*(B+b x)+(C+c x)*(D+d x)+e)+0) at hp
  simp only [add_zero] at hp
  change 0 < ∑ x, F (M x) at hp
  rw [sum_surj M h F] at hp
  have hh (A B C D e : Bit) :
      (∑ v : Four, phase ((A+v.1.1)*(B+v.1.2)+(C+v.2.1)*(D+v.2.2)+e)) =
        4*phase e := by
    revert A B C D e
    decide
  have hF : (∑ v, F v) = 4*phase e := hh A B C D e
  rw [hF] at hp
  by_contra he
  rw [show phase e = -1 from if_neg he] at hp
  have hn : 0 ≤ (Nat.card M.ker : Int) := by exact_mod_cast (Nat.zero_le _)
  omega

private theorem polar_product (a b x y u v : Bit) :
    (a+(x+u))*(b+(y+v))+(a+x)*(b+y)+(a+u)*(b+v)+a*b =
      u*y+v*x := by
  revert a b x y u v
  decide

/-- Normal form when the two pure directions are minimal and their sum
is the exceptional slice of positive bias. -/
theorem normal_form (n : Nat) (hn : Fintype.card W = 2^n)
    (f : W × (Bit × Bit) → Bit) (hf : degree 3 f) (hz : ∀ x, f (x,0)=0)
    (he : ∀ x : W, x+x=0)
    (h₁ : 4*weight (fun x : W => f (x,(1,0))) = Fintype.card W)
    (h₂ : 4*weight (fun x : W => f (x,(0,1))) = Fintype.card W)
    (hlo : Fintype.card W < 4*weight (fun x : W => f (x,(1,1))))
    (hhi : 2*weight (fun x : W => f (x,(1,1))) < Fintype.card W) :
    ∃ (a b c d : W →+ Bit) (A B C D l m r u : Bit),
      Function.Surjective (coords a b c d) ∧
      ∀ x s t, f (x,(s,t)) =
        s*(A+a x+l*t)*(B+b x+m*t)+t*(C+c x+r*s)*(D+d x+u*s) := by
  classical
  let incl : W →+ (W × (Bit × Bit)) := AddMonoidHom.inl _ _
  have hslice (s t : Bit) : degree 2 (fun x : W => f (x,(s,t))) := by
    have h := slice_degree_two hf incl 0 (fun x => by change f (0+(x,0))=0; rw [zero_add]; exact hz x) (0,(s,t))
    change degree 2 (fun x : W => f (0+(x,0)+(0,(s,t)))) at h
    simpa only [zero_add,Prod.mk_add_mk,add_zero] using h
  obtain ⟨a,b,A,B,_,hA⟩ := CubicTwoFlat.min_two_factors (fun x : W => f (x,(1,0))) (hslice 1 0) he h₁
  obtain ⟨c,d,C,D,_,hC⟩ := CubicTwoFlat.min_two_factors (fun x : W => f (x,(0,1))) (hslice 0 1) he h₂
  obtain ⟨k,L,hI⟩ := CubicTwoFlat.interaction_affine f hf hz
  let q (x : W) := f (x,(1,1))
  obtain ⟨P,hP⟩ := polar_of_degree_two (hslice 1 1)
  have hq (x : W) : q x = ((A+a x)*(B+b x))+((C+c x)*(D+d x))+(k+L x) := by
    have H := hI x 1 1
    simpa only [one_mul,hA,hC] using H
  have hp (x t : W) : P t x = a t*b x + b t*a x + (c t*d x + d t*c x) := by
    rw [hP]
    change q (x+t)+q x+q t+q 0 = _
    simp only [hq,map_zero,map_add,add_zero]
    rw [← polar_product A B (a x) (b x) (a t) (b t),
      ← polar_product C D (c x) (d x) (c t) (d t)]
    ring_nf
    simp only [show (2:Bit)=0 by decide,show (4:Bit)=0 by decide,mul_zero,zero_add,add_zero]
  have hsur := four_surj n hn q P hP hlo hhi a b c d hp
  have hzL (t : W) (ht : t ∈ (coords a b c d).ker) : L t = 0 := by
    have hM : coords a b c d t = 0 := ht
    have ha : a t=0 := congrArg (fun z : Four => z.1.1) hM
    have hb : b t=0 := congrArg (fun z : Four => z.1.2) hM
    have hc : c t=0 := congrArg (fun z : Four => z.2.1) hM
    have hd : d t=0 := congrArg (fun z : Four => z.2.2) hM
    have hR : P t=0 := by
      ext x
      simp [hp,ha,hb,hc,hd]
    have hpos : 0 < transform q 0 := by
      have h := bias_eq q
      have h' : 2 * weight q < Fintype.card W := hhi
      omega
    have hT : t ∈ radical P := by
      simp only [radical,Finset.mem_filter,Finset.mem_univ,true_and,hR]
    have H := radical_phase_trivial q P hP hpos t hT
    rw [hq t,hq 0,ha,hb,hc,hd] at H
    simp only [map_zero,add_zero,add_right_inj] at H
    exact add_left_cancel (H.trans (add_zero k).symm)
  obtain ⟨m,l,u,r,hLin⟩ := linear_factors a b c d L hsur hzL
  let K := k + (m*A+l*B+u*C+r*D)
  have hKL (x : W) : k+L x = m*(A+a x)+l*(B+b x)+u*(C+c x)+r*(D+d x)+K := by
    rw [hLin]
    dsimp only [K]
    ring_nf
    simp only [show (2:Bit)=0 by decide,mul_zero,zero_add,add_zero]
  let e := K+(l*m+r*u)
  have hComp (x : W) : q x = ((A+l)+a x)*((B+m)+b x)+((C+r)+c x)*((D+u)+d x)+e := by
    rw [hq,hKL]
    dsimp only [e]
    ring_nf
    simp only [show (2:Bit)=0 by decide,mul_zero,zero_add,add_zero]
  have hpos : 0 < transform q 0 := by
    have h := bias_eq q
    have h' : 2 * weight q < Fintype.card W := hhi
    omega
  have hzero := completion_constant a b c d hsur (A+l) (B+m) (C+r) (D+u) e (by
    have hE : q = _ := funext hComp
    rwa [← hE])
  have hk : K = l*m+r*u := by
    have h (a b : Bit) : a+b=0 → a=b := by revert a b; decide
    exact h _ _ hzero
  refine ⟨a,b,c,d,A,B,C,D,l,m,r,u,hsur,fun x s t => ?_⟩
  rw [hI,hA,hC,hKL,hk]
  convert CubicTwoFlat.complete_two_squares s t (A+a x) (B+b x) (C+c x) (D+d x) l m r u using 1; ring

#print axioms completion_constant
#print axioms normal_form
end Zaremsky.CubicComplete
