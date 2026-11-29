import ZaremskyShortTradeCube

namespace Zaremsky.ShortTrade
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.VolumeForms

noncomputable section
local instance (priority := low) (A : Type*) : DecidableEq A := Classical.decEq A
local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

private def unitPart {n : Nat} (D : Cube n → Int) (x : Cube n) : Int :=
  if D x%2=1 then if 0<D x then 1 else -1 else 0

private def extra {n : Nat} (D : Cube n → Int) (x : Cube n) : Int :=
  D x-unitPart D x

private theorem decomp {n : Nat} (D : Cube n → Int) (x : Cube n) : D x=unitPart D x+extra D x := by
  unfold extra
  omega

private theorem unit_on {n : Nat} (D : Cube n → Int) (x : Cube n) (hx : D x%2=1) :
    unitPart D x=1 ∨ unitPart D x= -1 := by
  simp [unitPart,hx]
  omega

private theorem unit_off {n : Nat} (D : Cube n → Int) (x : Cube n) (hx : D x%2≠1) :
    unitPart D x=0 := by simp [unitPart,hx]

private theorem variation_split {n : Nat} (D : Cube n → Int) :
    variation D=(oddRows D).card+variation (extra D) := by
  have H (x : Cube n) : (D x).natAbs=(if D x%2=1 then 1 else 0)+(extra D x).natAbs := by
    unfold extra unitPart
    split <;> rename_i h
    · split <;> omega
    · omega
  simp only [variation,H,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,
    mul_one,oddRows]
  rfl

private theorem extra_even {n : Nat} (D : Cube n → Int) (x : Cube n) : extra D x%2=0 := by
  unfold extra unitPart
  split
  · split <;> omega
  · omega

private theorem one_extra {n : Nat} (D : Cube n → Int) (hv : variation (extra D)≤2)
    (p : Cube n) (hp : extra D p≠0) :
    (extra D p=2 ∨ extra D p= -2) ∧ ∀ x≠p, extra D x=0 := by
  classical
  have hAbs (x : Cube n) (hx : extra D x≠0) : 2≤(extra D x).natAbs := by
    have he := extra_even D x
    omega
  have hL := Finset.single_le_sum (f:=fun x => (extra D x).natAbs) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ p)
  change (extra D p).natAbs ≤ variation (extra D) at hL
  refine ⟨by have h := hAbs p hp; omega,fun x hx => ?_⟩
  apply Classical.byContradiction
  intro hn
  have he := Finset.sum_le_sum_of_subset (f:=fun x => (extra D x).natAbs)
    (Finset.subset_univ ({p,x}:Finset (Cube n)))
  rw [Finset.sum_pair hx.symm] at he
  change (extra D p).natAbs + (extra D x).natAbs ≤ variation (extra D) at he
  have h1 := hAbs p hp
  have h2 := hAbs x hn
  omega

private def proj (i : Fin 3 → Fin n) : Cube n →+ Trip :=
  ⟨⟨fun x => (x (i 0),x (i 1),x (i 2)),rfl⟩,fun _ _ => rfl⟩

private theorem flat_project (H : Submodule Bit (Cube n)) (i : Fin 3 → Fin n)
    (h : Function.Bijective (fun x : H => fun j => x.val (i j))) :
    Function.Bijective ((proj i).comp H.subtype.toAddMonoidHom) := by
  constructor
  · intro x y he
    apply h.1
    funext j
    fin_cases j
    · exact congrArg (fun q : Trip => q.1) he
    · exact congrArg (fun q : Trip => q.2.1) he
    · exact congrArg (fun q : Trip => q.2.2) he
  · intro q
    obtain ⟨x,hx⟩ := h.2 ![q.1,q.2.1,q.2.2]
    refine ⟨x,Prod.ext (congrFun hx 0) (Prod.ext (congrFun hx 1) (congrFun hx 2))⟩

private theorem linear_trip (L : Trip →+ Bit) (v : Trip) :
    L v = L (1,0,0)*v.1+L (0,1,0)*v.2.1+L (0,0,1)*v.2.2 := by
  have H (t : Bit) : t=0 ∨ t=1 := by revert t; decide
  have h₁ (t : Bit) : L (t,0,0)=L (1,0,0)*t := by rcases H t with rfl|rfl <;> simp; exact map_zero L
  have h₂ (t : Bit) : L (0,t,0)=L (0,1,0)*t := by rcases H t with rfl|rfl <;> simp; exact map_zero L
  have h₃ (t : Bit) : L (0,0,t)=L (0,0,1)*t := by rcases H t with rfl|rfl <;> simp; exact map_zero L
  have he : v=(v.1,0,0)+(0,v.2.1,0)+(0,0,v.2.2) := by simp
  nth_rw 1 [he]
  rw [map_add,map_add,h₁,h₂,h₃]

private theorem pure_project (D : Cube n → Int) (P : Cube n → Trip) (s : Trip → Cube n)
    (hs : ∀ v, D (s v)%2=1 ∧ P (s v)=v)
    (huniq : ∀ x, D x%2=1 → x=s (P x))
    (v : Trip) : project P (unitPart D) v = unitPart D (s v) := by
  classical
  unfold project
  rw [Finset.sum_eq_single (s v)]
  · simp only [(hs v).2,ite_true]
  · intro x _ hx
    by_cases he : P x=v
    · rw [ite_eq_left he]
      apply unit_off
      intro hh
      exact hx (he ▸ huniq x hh)
    · exact ite_eq_right he
  · simp

private theorem project_decomp (D : Cube n → Int) (P : Cube n → Trip)
    (p : Cube n) (he : ∀ x≠p, extra D x=0) (v : Trip) :
    project P D v = project P (unitPart D) v + if P p=v then extra D p else 0 := by
  classical
  unfold project
  have H (x : Cube n) : (if P x=v then D x else 0) =
      (if P x=v then unitPart D x else 0)+(if P x=v then extra D x else 0) := by
    by_cases h : P x=v <;> simp [h]
    exact decomp D x
  simp only [H,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · intro x _ hx
    by_cases h : P x=v <;> simp [h,he x hx]
  · simp

/-- In a signed trade of total variation at most ten there are no repeated
rows or extra even copies: the eight points on the affine flat occur
once each, with signs given by the alternating cube character. -/
theorem short_trade (D : Cube n → Int) (h : Moments D) (hn : ∃ x, D x≠0)
    (hv : variation D≤10) :
    ∃ (o : Cube n) (H : Submodule Bit (Cube n)) (i : Fin 3 → Fin n) (e : Int),
      Nat.card H=8 ∧ (e=1 ∨ e= -1) ∧
      ∀ x, D x=if x-o∈H then e*topPhase (proj i x) else 0 := by
  classical
  obtain ⟨o,H,hH,hflat⟩ := short_trade_odd_flat D h hn hv
  obtain ⟨i,hi⟩ := three_pivots H hH
  let P := proj i
  let E : H ≃+ Trip := AddEquiv.ofBijective (P.comp H.subtype.toAddMonoidHom) (flat_project H i hi)
  let s (v : Trip) : Cube n := o+(E.symm (v-P o)).val
  have hOdd (v : Trip) : D (s v)%2=1 := (hflat _).mpr (by
    change o+(E.symm (v-P o)).val-o∈H
    rw [add_comm,add_sub_cancel_right]
    exact (E.symm _).property)
  have hProj (v : Trip) : P (s v)=v := by
    change P (o+(E.symm (v-P o)).val)=v
    rw [map_add]
    change P o+E (E.symm (v-P o))=v
    rw [E.apply_symm_apply,add_comm,sub_add_cancel]
  have hUniq (x : Cube n) (hx : D x%2=1) : x=s (P x) := by
    let y : H := ⟨x-o,(hflat x).mp hx⟩
    have hEq : E y=P x-P o := by change P (x-o)=_; rw [map_sub]
    change x=o+(E.symm (P x-P o)).val
    rw [← hEq,E.symm_apply_apply]
    change x=o+(x-o)
    rw [add_comm,sub_add_cancel]
  have hS : (oddRows D).card=8 := by
    have hh : (oddRows D).card = Nat.card H := by
      let : Fintype H := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      apply Finset.card_bij (fun x hx => (⟨x-o,(hflat x).mp (Finset.mem_filter.mp hx).2⟩ : H))
      · intro x hx
        exact Finset.mem_univ _
      · intro x hx y hy he
        have hd := congrArg Subtype.val he
        exact sub_left_inj.mp hd
      · intro y _
        have he : o+y.val-o=y.val := by rw [add_comm,add_sub_cancel_right]
        refine ⟨o+y.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hflat _).mpr (he.symm ▸ y.property)⟩,
          Subtype.ext he⟩
    exact hh.trans hH
  have hE : variation (extra D)≤2 := by have h := variation_split D; omega
  let f := project P D
  have hTop : ∀ v, f v=f (0,0,0)*topPhase v := projected_top D h (i 0) (i 1) (i 2)
  have hBase (v : Trip) : project P (unitPart D) v = unitPart D (s v) :=
    pure_project D P s (fun v => ⟨hOdd v,hProj v⟩) hUniq v
  have hNo : ∀ x, extra D x=0 := by
    intro p
    apply Classical.byContradiction
    intro hp
    obtain ⟨hp2,he⟩ := one_extra D hE p hp
    have hProjD (v : Trip) : f v = unitPart D (s v)+(if P p=v then extra D p else 0) := by
      change project P D v = _
      rw [project_decomp D P p he,hBase]
    have hSign : f (0,0,0)=1 ∨ f (0,0,0)= -1 := by
      let v : Trip := P p+(1,0,0)
      have hv : P p ≠ v := by
        intro hh
        have h' := congrArg Prod.fst hh
        change (P p).1=(P p).1+1 at h'
        have hzero := add_left_cancel (h'.symm.trans (add_zero (P p).1).symm)
        exact one_ne_zero hzero
      have h := hProjD v
      rw [ite_eq_right hv,add_zero,hTop] at h
      rcases unit_on D (s v) (hOdd v) with hu|hu <;>
        rcases topPhase_sign v with hs|hs <;> rw [hs,hu] at h <;> omega
    have hPsign : f (P p)=1 ∨ f (P p)= -1 := by
      rw [hTop]
      rcases hSign with hs|hs <;> rcases topPhase_sign (P p) with ht|ht <;> rw [hs,ht] <;> decide
    by_cases hPin : D p%2=1
    · have hEq : p=s (P p) := hUniq p hPin
      have hf := hProjD (P p)
      rw [ite_eq_left rfl,← hEq,← decomp] at hf
      have he := decomp D p
      have hU : unitPart D p=if 0<D p then 1 else -1 := ite_eq_left hPin
      rcases hp2 with hp'|hp' <;> rcases hPsign with hP'|hP' <;> rw [hP'] at hf <;>
        rw [hU,hp'] at he <;> split at he <;> omega
    · have hneq : p≠s (P p) := fun he => hPin (he ▸ hOdd (P p))
      obtain ⟨j,hj⟩ : ∃ j, p j≠s (P p) j := by
        by_contra! hJ
        exact hneq (funext hJ)
      let C (x : Cube n) : Int := phase (x j)
      have hC : ∑ x, D x*C x=0 := by
        have hc (u : Bit) : phase u = 1-2*(u.val:Int) := by revert u; decide
        have H (x : Cube n) : D x*C x=D x-2*(D x*((x j).val:Int)) := by
          unfold C
          rw [hc]
          ring
        simp only [H,Finset.sum_sub_distrib,← Finset.mul_sum,h.1,h.2.1 j,mul_zero,sub_zero]
      have hDelta :
          (∑ x, D x*C x) - (∑ x, D x*C (s (P x))) =
            extra D p*(C p-C (s (P p))) := by
        rw [← Finset.sum_sub_distrib]
        have hd (x : Cube n) : D x*C x-D x*C (s (P x)) =
            extra D x*(C x-C (s (P x))) := by
          by_cases hx : D x%2=1
          · simp only [← hUniq x hx,sub_self,mul_zero]
          · have hu := unit_off D x hx
            simp only [extra,hu,sub_zero,mul_sub]
        simp only [hd]
        rw [Finset.sum_eq_single p]
        · intro x _ hx
          simp [he x hx]
        · simp
      let L : Trip →+ Bit := ((LinearMap.proj j).comp H.subtype).toAddMonoidHom.comp E.symm.toAddMonoidHom
      have hL (v : Trip) : C (s v)=phase ((o j-L (P o))+L (1,0,0)*v.1+
          L (0,1,0)*v.2.1+L (0,0,1)*v.2.2) := by
        change phase (o j+L (v-P o))=_
        rw [map_sub,linear_trip L v]
        congr 1
        ring
      have hSgn : (∑ x, D x*C (s (P x)))=0 ∨ (∑ x, D x*C (s (P x)))=8 ∨
          (∑ x, D x*C (s (P x)))= -8 := by
        have hCo := project_sum P D (C ∘ s)
        change (∑ v, f v*C (s v)) = ∑ x, D x*C (s (P x)) at hCo
        rw [← hCo]
        change (∑ v, f v*C (s v))=0 ∨ (∑ v, f v*C (s v))=8 ∨ (∑ v, f v*C (s v))= -8
        let A := o j-L (P o)
        let a := L (1,0,0)
        let b := L (0,1,0)
        let c := L (0,0,1)
        have hW : (∑ v, f v*C (s v)) =
            f (0,0,0)*(∑ v : Trip, topPhase v * phase (A+a*v.1+b*v.2.1+c*v.2.2)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          rw [hTop v,hL,mul_assoc]
        rw [hW]
        have he := twisted_top_sum (o j-L (P o)) (L (1,0,0)) (L (0,1,0)) (L (0,0,1))
        rcases hSign with h|h <;> rcases he with u|u|u <;> rw [h,u] <;> decide
      have h2 (a b : Bit) : a≠b → phase a-phase b=2 ∨ phase a-phase b= -2 := by
        revert a b
        decide
      have hCD : C p-C (s (P p))=2 ∨ C p-C (s (P p))= -2 := h2 _ _ hj
      rw [hC] at hDelta
      rcases hp2 with hp'|hp' <;> rcases hCD with hD|hD <;>
        rw [hp',hD] at hDelta <;> omega
  have hAll (v : Trip) : f v=unitPart D (s v) := by
    have hEq : D=unitPart D := funext (fun x => by rw [decomp D x,hNo,add_zero])
    change project P D v=_
    conv_lhs => rw [hEq]
    exact hBase v
  have hSign : f (0,0,0)=1 ∨ f (0,0,0)= -1 := by
    rw [hAll]
    exact unit_on D _ (hOdd _)
  refine ⟨o,H,i,f (0,0,0),hH,hSign,fun x => ?_⟩
  have hx := decomp D x
  rw [hNo,add_zero] at hx
  by_cases hH' : x-o∈H
  · rw [ite_eq_left hH']
    have hh := hAll (P x)
    rw [← hUniq x ((hflat x).mpr hH'),← hx,hTop] at hh
    exact hh.symm
  · rw [ite_eq_right hH',hx]
    exact unit_off D x (fun he => hH' ((hflat x).mp he))

#print axioms short_trade
end
end Zaremsky.ShortTrade
