import ZaremskyVolumeRankOne

namespace Zaremsky.GeneralVolumeUniqueness
open Zaremsky.AffineBaseline Zaremsky.VolumeForms Zaremsky.VolumeContraction
variable {W : Type*} [AddCommGroup W] [Finite W]
variable {n : Nat}
omit [Finite W] in
private theorem sub_union (H A B : AddSubgroup W)
    (h : ∀ x∈H, x∈A ∨ x∈B) : H ≤ A ∨ H ≤ B := by
  classical
  by_cases ha : H ≤ A
  · exact Or.inl ha
  · right
    obtain ⟨u,hu,hua⟩ : ∃ u ∈ H, u∉A := by
      by_contra! he
      exact ha he
    have hub := (h u hu).resolve_left hua
    intro v hv
    by_contra hvb
    have hva := (h v hv).resolve_right hvb
    rcases h (u+v) (H.add_mem hu hv) with haz | hbz
    · apply hua
      have hx := A.sub_mem haz hva
      simpa only [add_sub_cancel_right] using hx
    · apply hvb
      have hx := B.sub_mem hbz hub
      simpa only [add_comm u v,add_sub_cancel_right] using hx

omit [Finite W] in
private theorem match_two (A B C D : AddSubgroup W)
    (hAB : ¬ A≤B) (hBA : ¬ B≤A) (hCD : ¬ C≤D) (hDC : ¬ D≤C)
    (he : ∀ x, (x∈A ∨ x∈B) ↔ (x∈C ∨ x∈D)) :
    (A=C ∧ B=D) ∨ (A=D ∧ B=C) := by
  have hA := sub_union A C D (fun x h => (he x).mp (Or.inl h))
  have hB := sub_union B C D (fun x h => (he x).mp (Or.inr h))
  have hC := sub_union C A B (fun x h => (he x).mpr (Or.inl h))
  have hD := sub_union D A B (fun x h => (he x).mpr (Or.inr h))
  rcases hA with ha|ha <;> rcases hB with hb|hb
  · exact (hC.elim (fun hc => hBA (hb.trans hc)) (fun hc => hAB (ha.trans hc))).elim
  · have hc := hC.resolve_right (fun hc => hCD (hc.trans hb))
    have hd := hD.resolve_left (fun hd => hDC (hd.trans ha))
    exact Or.inl ⟨le_antisymm ha hc,le_antisymm hb hd⟩
  · have hc := hC.resolve_left (fun hc => hCD (hc.trans ha))
    have hd := hD.resolve_right (fun hd => hDC (hd.trans hb))
    exact Or.inr ⟨le_antisymm ha hd,le_antisymm hb hc⟩
  · exact (hD.elim (fun hd => hBA (hb.trans hd)) (fun hd => hAB (ha.trans hd))).elim

private theorem cardCube (m : Nat) : Nat.card (Cube m)=2^m := by
  rw [Nat.card_eq_fintype_card,Fintype.card_pi_const,ZMod.card]
private theorem row_index (hn : 1≤n) (x : Cube n) :
    (rowSpace x).index=if x=0 then 1 else 2^(n-1) := by
  by_cases h : x=0
  · simp [rowSpace,h]
  have hc : Nat.card (rowSpace x)=2 := by
    let e : Bit → rowSpace x := fun b =>
      ⟨if b=0 then 0 else x,by rw [rowSpace_mem]; split <;> simp⟩
    have he : Function.Bijective e := by
      have hb : ∀ b : Bit,b=0 ∨ b=1 := by decide
      constructor
      · intro a b hab
        have H := congrArg Subtype.val hab
        rcases hb a with rfl|rfl <;> rcases hb b with rfl|rfl <;> simp [e,h,Ne.symm h] at H ⊢
      · intro y
        rcases (rowSpace_mem _ _).mp y.property with H|H|H
        · exact (h H).elim
        · exact ⟨0,Subtype.ext (by simpa [e] using H.symm)⟩
        · exact ⟨1,Subtype.ext (by simpa [e] using H.symm)⟩
    have H := Nat.card_congr (Equiv.ofBijective e he)
    rw [Nat.card_eq_fintype_card (α:=Bit),ZMod.card] at H
    exact H.symm
  have hm := (rowSpace x).card_mul_index
  have hpow : (2:Nat)^n=2*2^(n-1) := by
    conv_lhs => rw [show n=(n-1)+1 by omega]
    rw [pow_succ,Nat.mul_comm]
  rw [hc,cardCube,hpow] at hm
  rw [ite_eq_right h]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hm

private theorem index_mono (A B : AddSubgroup W) (h : A≤B) : B.index≤A.index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite) (AddSubgroup.index_dvd_of_le h)

omit [Finite W] in
private theorem incomparable (hn : 1≤n) (A B : W →+ Cube n) (hs : Function.Surjective (A.prod B)) :
    ¬ (A.ker ≤ B.ker) ∧ ¬ (B.ker ≤ A.ker) := by
  have hz : (1:Cube n) ≠ 0 := by
    intro he
    have H := congrFun he (⟨0,by omega⟩ : Fin n)
    exact (one_ne_zero : (1:Bit)≠0) H
  constructor
  · intro h
    obtain ⟨v,hv⟩ := hs (0,1)
    have hf : A v=0 := congrArg Prod.fst hv
    have hg : B v=1 := congrArg Prod.snd hv
    have hzero : B v=0 := h hf
    exact hz (hg.symm.trans hzero)
  · intro h
    obtain ⟨v,hv⟩ := hs (1,0)
    have hf : A v=1 := congrArg Prod.fst hv
    have hg : B v=0 := congrArg Prod.snd hv
    have hzero : A v=0 := h hg
    exact hz (hf.symm.trans hzero)

/-- If a sum of two leading volumes agrees with a jointly independent
pair, then the original pair is also jointly independent. -/
theorem joint_of_equal (hn : 2≤n) (A B C D : W →+ Cube n) (hc : Function.Surjective (C.prod D))
    (he : ∀ v,volume A v+volume B v=volume C v+volume D v) :
    Function.Surjective (A.prod B) := by
  classical
  let X := A.prod B
  let Y := C.prod D
  have hle : X.ker≤Y.ker := by
    intro x hx
    apply joint_radical hn C D hc x
    intro i v hi
    rw [←he]
    have hA : A x=0 := congrArg Prod.fst (show X x=0 from hx)
    have hB : B x=0 := congrArg Prod.snd (show X x=0 from hx)
    rw [volume_of_zero A v i (by rwa [hi]),volume_of_zero B v i (by rwa [hi]),add_zero]
  have h := index_mono X.ker Y.ker hle
  rw [AddSubgroup.index_ker X,AddSubgroup.index_ker Y,AddMonoidHom.range_eq_top.mpr hc,
    AddSubgroup.card_top] at h
  have : Fintype X.range := Fintype.ofFinite _
  have hinj : Function.Injective (X.range.subtype) := Subtype.val_injective
  have hc' := (Fintype.bijective_iff_injective_and_card (f:=X.range.subtype)).mpr ⟨hinj,by
    have hn := Nat.card_le_card_of_injective X.range.subtype hinj
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
    omega⟩
  intro u
  obtain ⟨⟨z,x,he⟩,hz⟩ := hc'.2 u
  exact ⟨x,he.trans hz⟩

omit [Finite W] in
/-- The two factor kernels are recoverable from the volume sum:
contracting by a fixed vector gives index at most 2^(n-1) exactly when
that vector lies in at least one factor kernel. -/
theorem recover_pair (hn : 3≤n) (A B C D : W →+ Cube n)
    (hAC : Function.Surjective (A.prod B)) (hCD : Function.Surjective (C.prod D))
    (he : ∀ v,volume A v+volume B v=volume C v+volume D v) :
    (A.ker=C.ker ∧ B.ker=D.ker) ∨ (A.ker=D.ker ∧ B.ker=C.ker) := by
  classical
  have detect (M N : W →+ Cube n) (hs : Function.Surjective (M.prod N)) (x : W) :
      x∈M.ker ∨ x∈N.ker ↔ (((rowSpace (M x)).prod (rowSpace (N x))).comap (M.prod N)).index≤2^(n-1) := by
    rw [AddSubgroup.index_comap_of_surjective _ hs,AddSubgroup.index_prod,row_index (by omega),row_index (by omega)]
    change (M x=0 ∨ N x=0) ↔ _
    have hp : 1<(2:Nat)^(n-1) := by
      have hh : (2:Nat)^1≤(2:Nat)^(n-1) := pow_le_pow_right₀ (by decide) (by omega)
      omega
    by_cases hm : M x=0 <;> by_cases hN : N x=0 <;> simp [hm,hN,hp.le]
    intro hc
    have H := Nat.mul_lt_mul_of_pos_right hp (by omega : 0<(2:Nat)^(n-1))
    omega
  obtain ⟨hA,hB⟩ := incomparable (by omega) A B hAC
  obtain ⟨hC,hD⟩ := incomparable (by omega) C D hCD
  apply match_two _ _ _ _ hA hB hC hD
  intro x
  rw [detect A B hAC,detect C D hCD]
  have h : ((rowSpace (A x)).prod (rowSpace (B x))).comap (A.prod B) =
      ((rowSpace (C x)).prod (rowSpace (D x))).comap (C.prod D) := by
    ext y
    rw [pair_radical hn _ _ hAC,pair_radical hn _ _ hCD]
    simp only [he]
  rw [h]

#print axioms recover_pair
#print axioms joint_of_equal
end Zaremsky.GeneralVolumeUniqueness
