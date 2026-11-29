import ZaremskyShortTradeParseval

namespace Zaremsky.ShortTrade
open scoped BigOperators
open Zaremsky.AffineBaseline 

noncomputable section
variable {T : Type*} [AddCommGroup T] [Module Bit T] [Fintype T]
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance (priority := low) (A : Type*) : DecidableEq A := Classical.decEq A

omit [Module Bit T] in
private theorem fiber_even (hT : Fintype.card T=16)
    (L : T →+ (Bit×Bit)) (v : Bit×Bit) :
    (Finset.univ.filter (fun x => L x=v)).card%2=0 := by
  classical
  by_cases hv : ∃ a, L a=v
  · obtain ⟨a,ha⟩ := hv
    let e : L.ker ≃ {x : T // L x=v} :=
      { toFun := fun x => ⟨a+x.val,by rw [map_add,ha,show L x.val=0 from x.property,add_zero]⟩
        invFun := fun x => ⟨x.val-a,by
          change L (x.val-a)=0
          rw [map_sub,ha,x.property,sub_self]⟩
        left_inv := fun x => by apply Subtype.ext; simp
        right_inv := fun x => by apply Subtype.ext; simp }
    have hcard : (Finset.univ.filter (fun x => L x=v)).card = Nat.card L.ker := by
      calc
        _ = Fintype.card {x : T // L x=v} :=
          (Fintype.card_of_subtype _ (by simp)).symm
        _ = Nat.card {x : T // L x=v} := Nat.card_eq_fintype_card.symm
        _ = _ := Nat.card_congr e.symm
    have h := L.ker.card_mul_index
    rw [Nat.card_eq_fintype_card (α:=T),hT] at h
    have hI : L.ker.index ≤ 4 := by
      rw [AddSubgroup.index_ker]
      have h := Nat.card_le_card_of_injective (fun x : L.range => x.val) Subtype.val_injective
      rwa [Nat.card_eq_fintype_card (α:=Bit×Bit),Fintype.card_prod,ZMod.card] at h
    have hp : 0<L.ker.index := by
      by_contra! H
      have he : L.ker.index=0 := by omega
      rw [he,mul_zero] at h
      omega
    rw [hcard]
    interval_cases (L.ker.index) <;> omega
  · have he : Finset.univ.filter (fun x => L x=v) = ∅ := by
      ext a
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,
        iff_false]
      exact fun h => hv ⟨a,h⟩
    simp [he]

private theorem full_quadratic_orth (hT : Fintype.card T=16) :
    QuadraticOrth (Finset.univ : Finset T) := by
  classical
  intro a b c d
  let L := a.toAddMonoidHom.prod b.toAddMonoidHom
  let v : Bit × Bit := (1-c,1-d)
  have hf (x : T) : (c+a x)*(d+b x)=(if L x=v then 1 else 0) := by
    have he (c d e f : Bit) : (c+e)*(d+f) = (if (e,f)=(1-c,1-d) then 1 else 0) := by
      revert c d e f; decide
    exact he _ _ _ _
  simp only [hf,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact (ZMod.natCast_eq_natCast_iff' _ 0 2).mpr (fiber_even hT L v)

private theorem no_spanning_ten (S : Finset T) (hT : Fintype.card T=16)
    (hs : QuadraticOrth S) (h10 : S.card=10) : False := by
  classical
  let U := (Finset.univ : Finset T) \ S
  have hu : U.card=6 := by
    dsimp [U]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,hT,h10]
  have hU : QuadraticOrth U := by
    intro a b c d
    have H := full_quadratic_orth hT a b c d
    rw [← Finset.sum_sdiff (Finset.subset_univ S),hs a b c d,add_zero] at H
    exact H
  have h := quadratic_minimum U hU (Finset.card_pos.mp (by omega))
  omega

def directions (S : Finset T) (o : T) : Submodule Bit T :=
  Submodule.span Bit ((fun x => x-o) '' (↑S : Set T))

def reduced (S : Finset T) (o : T) : Finset (directions S o) := by
  letI : Fintype (directions S o) := Fintype.ofFinite _
  exact Finset.univ.filter (fun x => o+x.val ∈ S)

theorem mem_reduced (S : Finset T) (o : T) (x : directions S o) :
    x∈reduced S o ↔ o+x.val ∈ S := by simp [reduced]

omit [Fintype T] in
private theorem reduced_image (S : Finset T) (o : T) (x : T) (hx : x∈S) : x-o ∈ directions S o :=
  Submodule.subset_span ⟨x,hx,rfl⟩

theorem reduced_card (S : Finset T) (o : T) : (reduced S o).card=S.card := by
  classical
  apply Finset.card_bij (fun x _ => o+x.val)
  · intro x hx
    exact (mem_reduced S o x).mp hx
  · intro x _ y _ h
    exact Subtype.ext (add_left_cancel h)
  · intro x hx
    let z : directions S o := ⟨x-o,reduced_image S o x hx⟩
    have hz : o+z.val=x := by
      change o+(x-o)=x
      rw [add_comm,sub_add_cancel]
    exact ⟨z,(mem_reduced S o z).mpr (hz.symm ▸ hx),hz⟩

theorem reduced_spanning (S : Finset T) (o : T) :
    Submodule.span Bit (↑(reduced S o) : Set (directions S o))=⊤ := by
  let H := directions S o
  let R := Submodule.span Bit (↑(reduced S o) : Set H)
  have h : R.map H.subtype = H := by
    dsimp only [R]
    rw [Submodule.map_span]
    have he : H.subtype '' (↑(reduced S o) : Set H) = (fun x : T => x-o) '' (↑S : Set T) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨o+z.val,(mem_reduced S o z).mp hz,by change o+z.val-o=z.val; rw [add_comm,add_sub_cancel_right]⟩
      · rintro ⟨y,hy,rfl⟩
        let z : H := ⟨y-o,reduced_image S o y hy⟩
        refine ⟨z,(mem_reduced S o z).mpr ?_,rfl⟩
        change o+(y-o)∈S
        rwa [add_comm,sub_add_cancel]
    rw [he]
    rfl
  apply top_unique
  intro x _
  have hy : x.val ∈ R.map H.subtype := h.symm ▸ x.property
  obtain ⟨y,hy,hEq⟩ := hy
  have hEq' : y=x := Subtype.ext hEq
  exact hEq' ▸ hy

theorem reduced_quadratic (S : Finset T) (o : T) (hs : QuadraticOrth S) :
    QuadraticOrth (reduced S o) := by
  classical
  intro a b c d
  obtain ⟨A,hA⟩ := a.exists_extend
  obtain ⟨B,hB⟩ := b.exists_extend
  have h := hs A B (c-A o) (d-B o)
  refine Eq.trans ?_ h
  symm
  apply Finset.sum_bij (fun y hy => (⟨y-o,reduced_image S o y hy⟩ : directions S o))
  · intro y hy
    apply (mem_reduced S o _).mpr
    change o+(y-o)∈S
    rwa [add_comm,sub_add_cancel]
  · intro x _ y _ hh
    have hxy := congrArg Subtype.val hh
    change x-o=y-o at hxy
    exact sub_left_inj.mp hxy
  · intro z hz
    have ha : o+z.val∈S := (mem_reduced S o z).mp hz
    refine ⟨o+z.val,ha,?_⟩
    apply Subtype.ext
    change o+z.val-o=z.val
    rw [add_comm,add_sub_cancel_right]
  · intro y hy
    have he₁ : A (y-o) = a ⟨y-o,reduced_image S o y hy⟩ :=
      LinearMap.congr_fun hA (⟨y-o,reduced_image S o y hy⟩ : directions S o)
    have he₂ : B (y-o) = b ⟨y-o,reduced_image S o y hy⟩ :=
      LinearMap.congr_fun hB (⟨y-o,reduced_image S o y hy⟩ : directions S o)
    rw [← he₁,← he₂,map_sub,map_sub]
    ring

/-- Below eleven points the nonempty odd support of any quadratic trade
is precisely a translate of a three-dimensional subspace. -/
theorem short_support_is_flat (S : Finset T) (hs : QuadraticOrth S)
    (hn : S.Nonempty) (hcap : S.card≤10) :
    ∃ (o : T) (H : Submodule Bit T), Nat.card H=8 ∧
      ∀ x : T, x∈S ↔ x-o ∈ H := by
  classical
  obtain ⟨o,ho⟩ := hn
  have hmin := quadratic_minimum S hs ⟨o,ho⟩
  have he := affine_even S (affine_of_quadratic S hs)
  have hc : S.card=8 ∨ S.card=10 := by omega
  letI : Fintype (directions S o) := Fintype.ofFinite _
  have h0 : 0∈reduced S o := (mem_reduced S o _).mpr (by simpa using ho)
  have hw : (reduced S o).card=8 ∨ (reduced S o).card=10 := by rwa [reduced_card]
  rcases small_spanning_card (reduced S o) h0 (reduced_spanning S o)
      (reduced_quadratic S o hs) hw with ⟨hr,hD⟩ | ⟨hx,hD⟩
  · have hfull : reduced S o = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,hD,hr]
    refine ⟨o,directions S o,by rw [Nat.card_eq_fintype_card,hD],?_⟩
    intro x
    refine ⟨reduced_image S o x,fun hx => ?_⟩
    let z : directions S o := ⟨x-o,hx⟩
    have hz : z∈reduced S o := by rw [hfull]; exact Finset.mem_univ _
    have h := (mem_reduced S o z).mp hz
    change o+(x-o) ∈ S at h
    rwa [add_comm,sub_add_cancel] at h
  · exact (no_spanning_ten (reduced S o) hD (reduced_quadratic S o hs) hx).elim

#print axioms short_support_is_flat
end
end Zaremsky.ShortTrade
