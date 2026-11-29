import ZaremskyLongMaskRanks

namespace Zaremsky.SidonProjection
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.CubicNormalForm
open Zaremsky.MaskProjection Zaremsky.QuadraticWeight Zaremsky.ShortMaskRanks

universe u
variable {A : Type u} [AddCommGroup A] [Module Bit A] [Fintype A]

def support (r : A→Bit) : Finset A := Finset.univ.filter (fun x=>r x=1)

def Sidon (r : A→Bit) : Prop := ∀ t≠(0:A),pairEnds r t≤2

omit [AddCommGroup A] [Module Bit A] in
theorem support_mem (r : A→Bit) (x : A) : x∈support r ↔ r x=1 := by simp [support]

omit [Fintype A] in
theorem binary_sub (a b : A) : a-b=a+b := by
  have h : -b=b := neg_eq_iff_add_eq_zero.mpr (binary_add_self b)
  rw [sub_eq_add_neg,h]

private theorem two_ends [DecidableEq A] (r : A→Bit) (hS : Sidon r)
    (a b : A) (hab : a≠b) (ha : r a=1) (hb : r b=1) :
    (Finset.univ.filter (fun x=>r x*r (x+(a+b))=1)) = {a,b} := by
  classical
  have ht : a+b≠0 := fun h=>hab (sub_eq_zero.mp ((binary_sub a b).trans h))
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_insert,Finset.mem_singleton] at hx
    apply Finset.mem_filter.mpr
    rcases hx with rfl|rfl
    · refine ⟨Finset.mem_univ _,?_⟩
      rw [←add_assoc,binary_add_self,zero_add,ha,hb,one_mul]
    · refine ⟨Finset.mem_univ _,?_⟩
      rw [add_left_comm,binary_add_self,add_zero,ha,hb,one_mul]
  · rw [Finset.card_pair hab]
    exact hS _ ht

theorem no_four (r : A→Bit) (hS : Sidon r) (D : Finset A)
    (hsub : D⊆support r) (hc : D.card=4) (hz : ∑ x∈D,x=0) : False := by
  classical
  have hSpos : 1<D.card := by omega
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hSpos
  let R := (D.erase a).erase b
  have hb' := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hr : R.card=2 := by dsimp [R]; rw [Finset.card_erase_of_mem hb',Finset.card_erase_of_mem ha,hc]
  obtain ⟨c,d,hcd,hcd'⟩ := Finset.card_eq_two.mp hr
  have hc' : c∈R := hcd'.symm ▸ Finset.mem_insert_self _ _
  have hd' : d∈R := hcd'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcD := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc')
  have hdD := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd')
  have he : c+d=a+b := by
    rw [←Finset.sum_erase_add D _ ha,←Finset.sum_erase_add (D.erase a) _ hb'] at hz
    change (∑ x∈R,x)+b+a=0 at hz
    rw [hcd',Finset.sum_insert (by simpa using hcd),Finset.sum_singleton] at hz
    have H : c+d+(b+a)=0 := by rwa [←add_assoc]
    calc
      c+d= -(b+a) := eq_neg_of_add_eq_zero_left H
      _=b+a := neg_eq_iff_add_eq_zero.mpr (binary_add_self _)
      _=a+b := add_comm _ _
  have hcB : c+(a+b)=d := by rw [←he,←add_assoc,binary_add_self,zero_add]
  have H := two_ends r hS a b hab ((support_mem _ _).mp (hsub ha)) ((support_mem _ _).mp (hsub hb))
  have hcS : c∈Finset.univ.filter (fun x=>r x*r (x+(a+b))=1) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rw [hcB,(support_mem _ _).mp (hsub hcD),(support_mem _ _).mp (hsub hdD),one_mul]
  rw [H,Finset.mem_insert,Finset.mem_singleton] at hcS
  exact hcS.elim (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc')) (Finset.ne_of_mem_erase hc')

/-- The Sidon property of each one-pair projection rules out a
six-element zero sum in the original. -/
theorem no_six (r : A→Bit) (ho : Orthogonal 3 r) (hs : Sidon r)
    (hProj : ∀ (t : A) (s : Step r t),Sidon s.q)
    (D : Finset A) (hsub : D⊆support r) (hc : D.card=6) (hz : ∑ x∈D,x=0) : False := by
  classical
  obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1<D.card by omega)
  let t := a+b
  have ht : t≠0 := fun h=>hab (sub_eq_zero.mp ((binary_sub a b).trans h))
  have hA := (support_mem r a).mp (hsub ha)
  have hB := (support_mem r b).mp (hsub hb)
  have hT : a+t=b := by dsimp [t]; rw [←add_assoc,binary_add_self,zero_add]
  obtain ⟨s⟩ := along r ho t a ht hA (hT.symm ▸ hB)
  obtain ⟨L,hL⟩ := s.chart.exists_leftInverse_of_injective ((LinearMap.ker_eq_bot (f:=s.chart)).mpr s.chart_inj)
  let z (x : A) := L (x-s.base)
  let P (x : A) := (z x).1
  let E := (D.erase a).erase b
  have hbE := Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
  have hEc : E.card=4 := by dsimp [E]; rw [Finset.card_erase_of_mem hbE,Finset.card_erase_of_mem ha,hc]
  have hChart (x : A) (hx : r x=1) : s.base+s.chart (z x)=x := by
    obtain ⟨v,hv⟩ := s.covers x hx
    have he : x-s.base=s.chart v := by rw [←hv,add_comm,add_sub_cancel_right]
    have hZ : z x=v := by
      change L (x-s.base)=v
      rw [he]
      exact DFunLike.congr_fun hL v
    rwa [hZ]
  have hVert (v : s.B×Bit) :
      s.chart v+t=s.chart (v.1,v.2+1) := by
    calc
      s.chart v+t = s.chart v+s.chart (0,1) := congrArg (s.chart v+·) s.vertical.symm
      _=s.chart (v+(0,1)) := (map_add s.chart _ _).symm
      _=_ := by
        have H : v+(0,1)=(v.1,v.2+1) := Prod.ext (add_zero v.1) rfl
        exact congrArg s.chart H
  have hEnds := two_ends r hs a b hab hA hB
  have hSame (x y : A) (hx : r x=1) (hy : r y=1) (he : P x=P y) (hne : x≠y) :
      x+t=y := by
    have hf : (z x).2≠(z y).2 := by
      intro h
      have hZ : z x=z y := Prod.ext he h
      exact hne ((hChart x hx).symm.trans (hZ ▸ hChart y hy))
    have hbit : ∀ p q : Bit,p≠q → p+1=q := by decide
    have H : ((z x).1,(z x).2+1)=z y := Prod.ext he (hbit _ _ hf)
    rw [←hChart x hx,add_assoc,hVert,H,hChart y hy]
  have hAB : P a=P b := by
    have ha' : b-s.base=s.chart (z a)+t := by
      calc
        b-s.base=(a+t)-s.base := congrArg (·-s.base) hT.symm
        _=(s.base+s.chart (z a)+t)-s.base := congrArg (fun x=>x+t-s.base) (hChart a hA).symm
        _=_ := by abel
    have hZ : z b=((z a).1,(z a).2+1) := by
      change L (b-s.base)=_
      rw [ha',hVert]
      exact DFunLike.congr_fun hL _
    exact (congrArg Prod.fst hZ).symm
  have hx0 (x : A) (hx : x∈E) : x≠a ∧ x≠b :=
    ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx),Finset.ne_of_mem_erase hx⟩
  have hxD (x : A) (hx : x∈E) : r x=1 :=
    (support_mem _ _).mp (hsub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
  have hxPair (x : A) (hx : x∈E) : r (x+t)=0 := by
    have hbit : ∀ b : Bit,b=0 ∨ b=1 := by decide
    rcases hbit (r (x+t)) with h|h
    · exact h
    exfalso
    have h' : x∈(Finset.univ.filter (fun x=>r x*r (x+t)=1)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hxD x hx,h,one_mul]⟩
    rw [hEnds,Finset.mem_insert,Finset.mem_singleton] at h'
    exact h'.elim (hx0 x hx).1 (hx0 x hx).2
  have hPmem (x : A) (hx : x∈E) : s.q (P x)=1 := by
    have hZ : s.patch (z x)=1 := by rw [s.charted,hChart x (hxD x hx)]; exact hxD x hx
    have hOther : s.patch ((z x).1,(z x).2+1)=0 := by
      rw [s.charted,←hVert,←add_assoc,hChart x (hxD x hx)]
      exact hxPair x hx
    rw [s.projected]
    change s.patch ((z x).1,0)+s.patch ((z x).1,1)=1
    have hb : ∀ b : Bit,b=0 ∨ b=1 := by decide
    have hZ' : s.patch ((z x).1,(z x).2)=1 := hZ
    rcases hb (z x).2 with h|h <;> rw [h] at hZ' hOther
    · rw [zero_add] at hOther
      rw [hZ',hOther,add_zero]
    · rw [show (1:Bit)+1=0 by decide] at hOther
      rw [hZ',hOther,zero_add]
  have hInj : Set.InjOn P E := by
    intro x hx y hy he
    by_cases hne : x=y
    · exact hne
    exfalso
    have h' := hSame x y (hxD x hx) (hxD y hy) he hne
    have hx' := hxPair x hx
    rw [h',hxD y hy] at hx'
    contradiction
  let π := (LinearMap.fst Bit s.B Bit).comp L
  have hsum : (∑ x∈D,P x)=0 := by
    change (∑ x∈D,π (x-s.base))=0
    rw [←map_sum,Finset.sum_sub_distrib,Finset.sum_const,hc,←Nat.cast_smul_eq_nsmul Bit,hz]
    rw [show ((6:Nat):Bit)=0 by decide,zero_smul,sub_zero,map_zero]
  rw [←Finset.sum_erase_add D _ ha,←Finset.sum_erase_add (D.erase a) _ hbE,←hAB,
    add_assoc,binary_add_self,add_zero] at hsum
  let Z := E.image P
  have hcZ : Z.card=4 := by dsimp [Z]; rw [Finset.card_image_of_injOn hInj,hEc]
  have hzZ : (∑ x∈Z,x)=0 := by
    dsimp [Z]
    rw [Finset.sum_image hInj]
    exact hsum
  exact no_four s.q (hProj t s) Z
    (fun z hz => by obtain ⟨x,hx,h⟩ := Finset.mem_image.mp hz; exact (support_mem _ _).mpr (h ▸ hPmem x hx))
    hcZ hzZ

#print axioms no_four
#print axioms no_six
end Zaremsky.SidonProjection
