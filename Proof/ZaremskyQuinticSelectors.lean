import ZaremskyQuinticFlatObstructions

namespace Zaremsky.QuinticSelectors
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.AffineFibers Zaremsky.TwoFlatObstruction Zaremsky.QuinticFlatObstructions

variable {H J U U' : Type} [AddCommGroup H] [AddCommGroup J]
  [AddCommGroup U] [AddCommGroup U']

noncomputable section
local instance {X : Type} [AddCommGroup X] (M : V →+ X) : Fintype M.ker := Fintype.ofFinite _

def append (E : H×J ≃+ V) (M : H →+ U) : V →+ (J×U) :=
  ((AddMonoidHom.snd H J).prod (M.comp (AddMonoidHom.fst H J))).comp E.symm.toAddMonoidHom

theorem append_eval (E : H×J ≃+ V) (M : H →+ U) (x : H) (j : J) :
    append E M (E (x,j))=(j,M x) := by
  change ((E.symm (E (x,j))).2,M (E.symm (E (x,j))).1)=_
  rw [E.symm_apply_apply]

theorem append_surj (E : H×J ≃+ V) (M : H →+ U) (h : Function.Surjective M) :
    Function.Surjective (append E M) := by
  rintro ⟨j,u⟩
  obtain ⟨x,hx⟩ := h u
  exact ⟨E (x,j),by rw [append_eval,hx]⟩

private theorem lifted_fiber (E : H×J ≃+ V) (M : H →+ U)
    (b : V) (x y : H) (s t : J) :
    append E M (b+E (x,s))=append E M (b+E (y,t)) ↔ s=t ∧ M x=M y := by
  rw [map_add,map_add,add_right_inj,append_eval,append_eval,Prod.mk.injEq]

theorem flat_impossible (F : Word→Int) (E : H×J ≃+ V) (b : V) (j : J)
    (M : H →+ U) (u : U) (hM : Function.Surjective M) (hC : Nat.card J*Nat.card U=32)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels, 0≤walsh F a)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (h : ∀ x, M x=u → oddMask F (b+E (x,j))=1) : False := by
  obtain ⟨y,hy⟩ := hM u
  let A := append E M
  have hc : Nat.card A.ker=512 := by
    have hh := card_ker A (append_surj E M hM)
    rw [Nat.card_prod,hC] at hh
    omega
  apply QuinticFlatObstructions.flat_impossible F A (b+E (y,j)) hc h0 hpos hpar hcap
  intro v hv
  obtain ⟨⟨x,s⟩,he⟩ := E.surjective (v-b)
  have he' : v=b+E (x,s) := by rw [he,add_comm,sub_add_cancel]
  rw [he'] at hv ⊢
  have hh := (lifted_fiber E M b x y s j).mp hv
  rw [hh.1]
  exact h x (hh.2.trans hy)

theorem two_flat_impossible (F : Word→Int) (E : H×J ≃+ V) (b : V) (j : J)
    (M : H →+ U) (N : H →+ U') (u : U) (v : U') (hMN : Function.Surjective (M.prod N))
    (hC : Nat.card J*Nat.card U=32) (hC' : Nat.card J*Nat.card U'=32)
    (hI : 256≤Nat.card J*(Nat.card U*Nat.card U'))
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels, 0≤walsh F a)
    (hpar : ∀ a∈labels,F a%2=w a%2)
    (h : ∀ x, (M x=u ↔ N x≠v) → oddMask F (b+E (x,j))=1) : False := by
  obtain ⟨y,hy⟩ := hMN (u,v)
  have hy₁ : M y=u := congrArg Prod.fst hy
  have hy₂ : N y=v := congrArg Prod.snd hy
  let A := append E M
  let B := append E N
  let D := append E (M.prod N)
  have ha : Function.Surjective M := fun u => by obtain ⟨x,hx⟩ := hMN (u,0); exact ⟨x,congrArg Prod.fst hx⟩
  have hb : Function.Surjective N := fun v => by obtain ⟨x,hx⟩ := hMN (0,v); exact ⟨x,congrArg Prod.snd hx⟩
  have ha' : Nat.card A.ker=512 := by
    have hh := card_ker A (append_surj E M ha)
    rw [Nat.card_prod,hC] at hh
    omega
  have hb' : Nat.card B.ker=512 := by
    have hh := card_ker B (append_surj E N hb)
    rw [Nat.card_prod,hC'] at hh
    omega
  have hd : Nat.card D.ker≤64 := by
    have hh := card_ker D (append_surj E (M.prod N) hMN)
    have hh' := Nat.mul_le_mul_left (Nat.card D.ker) hI
    rw [Nat.card_prod,Nat.card_prod] at hh
    rw [hh] at hh'
    omega
  let z := b+E (y,j)
  have hd' : points (fiber A z) ∩ points (fiber B z)= points (fiber D z) := by
    ext l
    obtain ⟨w,rfl⟩ := QuadraticMaskSpectrum.encode_surj l
    obtain ⟨⟨x,s⟩,he⟩ := E.surjective (w-b)
    have he' : w=b+E (x,s) := by rw [he,add_comm,sub_add_cancel]
    rw [Finset.mem_inter,mem_fiber,mem_fiber,mem_fiber,he']
    change (append E M (b+E (x,s)) = append E M (b+E (y,j)) ∧
      append E N (b+E (x,s)) = append E N (b+E (y,j))) ↔
      append E (M.prod N) (b+E (x,s)) = append E (M.prod N) (b+E (y,j))
    simp only [lifted_fiber,AddMonoidHom.prod_apply,Prod.mk.injEq]
    tauto
  apply QuinticFlatObstructions.two_flat_impossible F A B z z ha' hb'
    (by rwa [hd',card_fiber]) h0 hpos hpar
  intro w hw
  obtain ⟨⟨x,s⟩,he⟩ := E.surjective (w-b)
  have he' : w=b+E (x,s) := by rw [he,add_comm,sub_add_cancel]
  rw [he'] at hw ⊢
  change (append E M (b+E (x,s)) = append E M (b+E (y,j)) ↔
      append E N (b+E (x,s)) ≠ append E N (b+E (y,j))) at hw
  simp only [ne_eq,lifted_fiber,hy₁,hy₂] at hw
  have hs : s=j := by by_contra hs; simp [hs] at hw
  rw [hs] at hw ⊢
  exact h x (by simpa using hw)

#print axioms flat_impossible
#print axioms two_flat_impossible
end
end Zaremsky.QuinticSelectors
