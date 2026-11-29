import ZaremskyQuarterTrade

namespace Zaremsky.QuarterArray
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.VolumeForms
open Zaremsky.QuarterTrade

private def rowBit (L : Law) (r : Row) (i : Col) : Bit := if L.y r i=1 then 0 else 1

private theorem rowBit_phase (L : Law) (r : Row) (i : Col) : phase (rowBit L r i)=L.y r i := by
  rcases L.sign r i with h|h <;> simp [rowBit,phase,h]

private theorem phase_injective' : Function.Injective phase := by
  intro a b
  revert a b
  decide

private theorem phase_sum {I : Type*} (S : Finset I) (b : I → Bit) :
    phase (∑ i ∈ S, b i) = ∏ i ∈ S, phase (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [phase]
  | insert a s ha ih => rw [Finset.sum_insert ha,Finset.prod_insert ha,phase_add,ih]

private def multiplicity {A : Type*} [DecidableEq A]
    (u : Row → A) (S : Finset Row) (x : A) : Int :=
  (S.filter (fun r => u r=x)).card

private theorem multiplicity_moment {A : Type*} [Fintype A] [DecidableEq A]
    (u : Row → A) (S : Finset Row) (f : A → Int) :
    (∑ x, multiplicity u S x*f x)=∑ r ∈ S, f (u r) := by
  have h (x : A) : multiplicity u S x*f x =
      ∑ r ∈ S, if u r=x then f x else 0 := by
    rw [←Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,multiplicity]
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun r _ => by simp)

private theorem orientation_combine (L : Law) (i j : Col) (f : Row → Int) :
    let P := (L.separating i j).filter (fun r => L.y r i=1)
    let N := (L.separating i j).filter (fun r => L.y r i= -1)
    (∑ r ∈ P,f r)+(∑ r ∈ N,f r)=∑ r ∈ L.separating i j,f r := by
  dsimp only
  rw [←Finset.sum_union]
  · congr 1
    ext r
    simp only [Finset.mem_union,Finset.mem_filter]
    exact ⟨fun e => e.elim And.left And.left,fun hs => (L.sign r i).elim
      (fun e => Or.inl ⟨hs,e⟩) (fun e => Or.inr ⟨hs,e⟩)⟩
  · apply Finset.disjoint_left.mpr
    intro r h₁ h₂
    have h₁' := (Finset.mem_filter.mp h₁).2
    have h₂' := (Finset.mem_filter.mp h₂).2
    omega

private theorem orientation_diff (L : Law) (i j : Col) (f : Row → Int) :
    let P := (L.separating i j).filter (fun r => L.y r i=1)
    let N := (L.separating i j).filter (fun r => L.y r i= -1)
    2*((∑ r ∈ P,f r)-(∑ r ∈ N,f r))=∑ r,(L.y r i-L.y r j)*f r := by
  dsimp only
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib,Finset.mul_sum,Law.separating,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  rcases L.sign r i with hi|hi <;> rcases L.sign r j with hj|hj <;>
    simp [hi,hj]

private theorem separating_moment (L : Law) (i j : Col) (f : Row → Int) :
    2*(∑ r ∈ L.separating i j,f r) = (∑ r,f r)-(∑ r,L.y r i*L.y r j*f r) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Law.separating, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  rcases L.sign r i with hi|hi <;> rcases L.sign r j with hj|hj <;>
    simp [hi,hj] <;> ring

private theorem bit_sum_chart (b : Option (Fin 12) → Bit) (e : Bit)
    (h : (∑ i,b i)=e) :
    e+(∑ i : Fin 12, (b (some i)+b none))=b none := by
  rw [Fintype.sum_option] at h
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul Bit]
  rw [show ((12 : Nat) : Bit)=0 by decide,zero_smul,add_zero,←h]
  have H := CubicNormalForm.binary_add_self (∑ i : Fin 12,b (some i))
  rw [add_assoc,H,add_zero]

/-- Fifth signs have the exact magnitude of one quarter-scaled unit. -/
def Law.FifthBound (L : Law) : Prop :=
  ∀ i j k l m : Col, i≠j → i≠k → i≠l → i≠m → j≠k → j≠l → j≠m →
    k≠l → k≠m → l≠m →
    (∑ r, L.y r i*L.y r j*L.y r k*L.y r l*L.y r m).natAbs≤4

/-- A positive pair is a transposition symmetry on the correlation matrix.
This is the consequence of equality of the two lists needed for the rank
argument. -/
theorem Law.positive_swap (L : Law) (hfive : L.FifthBound)
    (i j : Col) (hij : i≠j) (hpos : 0 < ∑ r,L.y r i*L.y r j)
    (k : Col) (hki : k≠i) (hkj : k≠j) :
    (∑ r,L.y r i*L.y r k)=(∑ r,L.y r j*L.y r k) := by
  classical
  let I := {k : Col // k≠i ∧ k≠j}
  have hI : Fintype.card I=13 := by
    rw [show Fintype.card I = ((Finset.univ : Finset Col).erase i |>.erase j).card from
       (Fintype.card_subtype (fun k : Col => k≠i ∧ k≠j)).trans (congrArg Finset.card (by
        ext t
        simp [and_left_comm, and_comm]))]
    rw [Finset.card_erase_of_mem (by simp [hij.symm]),Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin]
  let C := Option (Fin 12)
  let E : C ≃ I := Fintype.equivOfCardEq (by rw [hI]; rfl)
  let col (t : C) : Col := E t
  have hcoli (t : C) : col t≠i := (E t).property.1
  have hcolj (t : C) : col t≠j := (E t).property.2
  have hcoln : Function.Injective col := fun _ _ he => E.injective (Subtype.ext he)
  let S := L.separating i j
  let P := S.filter (fun r => L.y r i=1)
  let N := S.filter (fun r => L.y r i= -1)
  let b (r : Row) (t : C) : Bit := rowBit L r (col t)
  let u (r : Row) (t : Fin 12) : Bit := b r (some t)+b r none
  let p := multiplicity u P
  let n := multiplicity u N
  have hP (f : Cube 12 → Int) : (∑ x,p x*f x)=∑ r ∈ P, f (u r) :=
    multiplicity_moment u P f
  have hN (f : Cube 12 → Int) : (∑ x,n x*f x)=∑ r ∈ N, f (u r) :=
    multiplicity_moment u N f
  have hdiff (f : Cube 12 → Int) :
      2*(∑ x,(p x-n x)*f x)=∑ r,(L.y r i-L.y r j)*f (u r) := by
    simp only [sub_mul,Finset.sum_sub_distrib,hP,hN]
    simpa only [Function.comp_apply,sub_mul,Finset.sum_sub_distrib] using orientation_diff L i j (f ∘ u)
  have hcomb (f : Cube 12 → Int) :
      (∑ x,(p x+n x)*f x)=∑ r ∈ S, f (u r) := by
    simp only [add_mul,Finset.sum_add_distrib,hP,hN]
    exact orientation_combine L i j (f ∘ u)
  have hmass : (∑ x,(p x+n x))≤10 := by
    have hh := hcomb (fun _ => 1)
    simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at hh
    have hse := L.sep_count i j
    obtain ⟨z,_,_,hodd,hz⟩ := L.pairRange i j hij
    change _=24-2*(S.card : Int) at hse
    change _=(S.card : Int) at hh
    omega
  have htw (r : Row) (t : Fin 12) :
      phase (u r t)=L.y r (col (some t))*L.y r (col none) := by
    simp only [u,b,phase_add,rowBit_phase]
  have htest (f : Cube 12 → Int) (g : Row → Int)
      (hfg : ∀ r, f (u r)=g r)
      (hg : (∑ r,L.y r i*g r)=∑ r,L.y r j*g r) :
      (∑ x,(p x-n x)*f x)=0 := by
    have hh := hdiff f
    simp only [hfg,sub_mul,Finset.sum_sub_distrib] at hh
    rw [hg,sub_self] at hh
    rw [←Finset.sum_sub_distrib] at hh
    simp_rw [←sub_mul] at hh
    change 2*(∑ x : Cube 12, (p x-n x)*f x)=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (by decide)
  have hfirst (t : Fin 12) : (∑ x,(p x-n x)*phase (x t))=0 := by
    apply htest _ _ (fun r => htw r t)
    simp only [←mul_assoc]
    have hn : col (some t) ≠ col none := fun e => by cases hcoln e
    rw [L.triple i _ _ (Ne.symm (hcoli _)) (Ne.symm (hcoli _)) hn,
      L.triple j _ _ (Ne.symm (hcolj _)) (Ne.symm (hcolj _)) hn]
  have hz : (∑ x,(p x-n x))=0 := by
    have h := htest (fun _ => 1) (fun _ => 1) (fun _ => rfl) (by simp [L.first])
    simpa only [mul_one] using h
  have hZ2 (t q : Fin 12) : (∑ x,(p x-n x)*(phase (x t)*phase (x q)))=0 := by
    by_cases he : t=q
    · subst q
      have hs (x : Cube 12) : phase (x t)*phase (x t)=1 := by
        rcases phase_sign (x t) with h|h <;> simp [h]
      simp only [hs,mul_one,hz]
    have hh (r : Row) : phase (u r t)*phase (u r q)=L.y r (col (some t))*L.y r (col (some q)) := by
      rw [htw,htw]
      rcases L.sign r (col none) with h|h <;> rw [h] <;> ring
    apply htest _ _ hh
    simp only [←mul_assoc]
    have hn : col (some t) ≠ col (some q) := fun e => he (Option.some.inj (hcoln e))
    rw [L.triple i _ _ (Ne.symm (hcoli _)) (Ne.symm (hcoli _)) hn,
      L.triple j _ _ (Ne.symm (hcolj _)) (Ne.symm (hcolj _)) hn]
  have hm : ShortTrade.Moments (p-n) := by
    refine ⟨hz,?_,?_⟩
    · intro t
      have h := hfirst t
      have hh (x : Cube 12) : (p x-n x)*phase (x t) =
          (p x-n x)-2*((p x-n x)*(x t).val) := by rw [phase_val]; ring
      rw [Finset.sum_congr rfl (fun x _ => hh x)] at h
      simp only [Finset.sum_sub_distrib,←Finset.mul_sum,hz] at h
      change (∑ x : Cube 12, (p x-n x)*(x t).val)=0
      omega
    · intro t q
      have hf (v : Bit) : 2*(v.val : Int)=1-phase v := by rw [phase_val]; ring
      let D := fun x => p x-n x
      have hh (x : Cube 12) : 4*(D x*(x t).val*(x q).val) =
          D x-D x*phase (x t)-D x*phase (x q)+D x*(phase (x t)*phase (x q)) := by
        have he : 4*(D x*(x t).val*(x q).val) = D x*(2*(x t).val)*(2*(x q).val) := by ring
        rw [he,hf,hf]
        ring
      have h := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _ => hh x)
      simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,D,
        hz,hfirst,hZ2,sub_zero,add_zero] at h
      change (∑ x : Cube 12, (p x-n x)*(x t).val*(x q).val)=0
      omega
  let e : Bit := if L.s= -1 then 0 else 1
  have he (r : Row) (hr : r ∈ S) : (∑ t : C,b r t)=e := by
    apply phase_injective'
    have hrec : (∏ t : C,L.y r (col t)) * (L.y r i*L.y r j)=L.s := by
      have hh := Finset.prod_sdiff (s₁:=({i,j}:Finset Col)) (Finset.subset_univ _) (f := L.y r)
      rw [L.product,Finset.prod_insert (by simp [hij]),Finset.prod_singleton] at hh
      rw [←hh]
      congr 1
      calc
        _ = ∏ a : I, L.y r a := Fintype.prod_equiv E _ (fun a : I => L.y r a) (fun _ => rfl)
        _ = _ := (Finset.prod_subtype (p:=fun a => a≠i ∧ a≠j) _ (fun _ => by simp)
            (L.y r)).symm
    have hsep : L.y r i≠L.y r j := (Finset.mem_filter.mp hr).2
    have hneg : L.y r i*L.y r j= -1 := by
      rcases L.sign r i with hi|hi <;> rcases L.sign r j with hj|hj <;> simp_all
    have hsgn : L.s=1 ∨ L.s= -1 := by
      rw [←L.product r]
      have hphase := phase_sum (Finset.univ : Finset Col) (rowBit L r)
      simp only [rowBit_phase] at hphase
      rw [←hphase]
      exact phase_sign _
    rw [phase_sum]
    simp only [b,rowBit_phase]
    rw [hneg,mul_neg_one] at hrec
    rcases hsgn with h|h
    · have he : phase e= -1 := by simp [e,h,phase]
      rw [he]; omega
    · have he : phase e=1 := by simp [e,h,phase]
      rw [he]; omega
  let A : Cube 12 →ₗ[Bit] Bit := ∑ t : Fin 12, LinearMap.proj t
  let a : C → Cube 12 →ₗ[Bit] Bit := fun t => t.elim A (fun q => LinearMap.proj q+A)
  have ha (r : Row) (hr : r ∈ S) (t : C) : e+a t (u r)=b r t := by
    have hA : A (u r)=∑ q : Fin 12, u r q := by
      dsimp [A]
      rw [LinearMap.sum_apply]
      rfl
    have hh := bit_sum_chart (b r) e (he r hr)
    change e+(∑ q : Fin 12,u r q)=b r none at hh
    cases t with
    | none => simpa only [a,Option.elim,hA] using hh
    | some t =>
      simp only [a,Option.elim,LinearMap.add_apply,LinearMap.proj_apply,hA]
      rw [←add_assoc,add_comm e,add_assoc,hh]
      simp only [u,add_assoc,CubicNormalForm.binary_add_self,add_zero]
  have hphase (r : Row) (hr : r ∈ S) (t : C) :
      phase (e+a t (u r))=L.y r (col t) := by rw [ha r hr t]; exact rowBit_phase L r _
  have hB1 (t : C) : (∑ x,(p x+n x)*phase (e+a t x)).natAbs≤2 := by
    rw [hcomb (fun x => phase (e+a t x)),Finset.sum_congr rfl (fun r hr => hphase r hr t)]
    have h := L.separating_sum i j (col t)
    rw [L.first,L.triple i j _ hij (Ne.symm (hcoli _)) (Ne.symm (hcolj _))] at h
    change 2*(∑ r ∈ S, L.y r (col t))=4-0 at h
    rw [show (∑ r ∈ S,L.y r (col t))=2 by omega]
    decide
  have hB3 (t q v : C) (htq : t≠q) (htv : t≠v) (hqv : q≠v) :
      (∑ x,(p x+n x)*phase (e+e+e+(a t+a q+a v) x)).natAbs≤2 := by
    rw [hcomb (fun x => phase (e+e+e+(a t+a q+a v) x))]
    have hh (r : Row) (hr : r∈S) :
        phase (e+e+e+(a t+a q+a v) (u r)) = L.y r (col t)*L.y r (col q)*L.y r (col v) := by
      simp only [LinearMap.add_apply]
      rw [show e+e+e+(a t (u r)+a q (u r)+a v (u r)) =
        (e+a t (u r))+(e+a q (u r))+(e+a v (u r)) by ring]
      rw [phase_add,phase_add,hphase r hr,hphase r hr,hphase r hr]
    rw [Finset.sum_congr rfl hh]
    have h := separating_moment L i j (fun r => L.y r (col t)*L.y r (col q)*L.y r (col v))
    rw [L.triple _ _ _ (fun e => htq (hcoln e)) (fun e => htv (hcoln e)) (fun e => hqv (hcoln e))] at h
    have h5 := hfive i j (col t) (col q) (col v) hij
      (Ne.symm (hcoli _)) (Ne.symm (hcoli _)) (Ne.symm (hcoli _))
      (Ne.symm (hcolj _)) (Ne.symm (hcolj _)) (Ne.symm (hcolj _))
      (fun e => htq (hcoln e)) (fun e => htv (hcoln e)) (fun e => hqv (hcoln e))
    simp only [mul_assoc] at h h5 ⊢
    change 2*(∑ r ∈ S,L.y r (col t)*(L.y r (col q)*L.y r (col v))) = 0-(∑ r,L.y r i*(L.y r j*(L.y r (col t)*(L.y r (col q)*L.y r (col v))))) at h
    omega
  have hfixed (x : Cube 12) (hx : 0<p x+n x) : (∑ t : C,(e+a t x))=e := by
    have hex : ∃ r ∈ S, u r=x := by
      by_cases hh : ∃ r ∈ S, u r=x
      · exact hh
      exfalso
      have hp : (P.filter (fun r => u r=x))=∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun r hr =>
          hh ⟨r,(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1,(Finset.mem_filter.mp hr).2⟩)
      have hn : (N.filter (fun r => u r=x))=∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun r hr =>
          hh ⟨r,(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1,(Finset.mem_filter.mp hr).2⟩)
      simp only [p,n,multiplicity,hp,hn,Finset.card_empty,Nat.cast_zero,add_zero,lt_self_iff_false] at hx
    obtain ⟨r,hr,hx⟩ := hex
    rw [←hx]
    simpa only [ha r hr] using he r hr
  have hI' : Fintype.card C%2=1 := by change Fintype.card (Option (Fin 12))%2=1; decide
  have hp0 : p=n := lists_equal p n (fun _ => Int.natCast_nonneg _) (fun _ => Int.natCast_nonneg _)
    hmass hm (fun _ => e) a hI' hB1 hB3 ⟨e,hfixed⟩
  let t := E.symm ⟨k,hki,hkj⟩
  have ht : col t=k := congrArg Subtype.val (E.apply_symm_apply ⟨k,hki,hkj⟩)
  have hdf := hdiff (fun x => phase (e+a t x))
  rw [hp0] at hdf
  simp only [sub_self,zero_mul,Finset.sum_const_zero,mul_zero] at hdf
  have hout (r : Row) : (L.y r i-L.y r j)*phase (e+a t (u r)) = (L.y r i-L.y r j)*L.y r k := by
    by_cases hr : r∈S
    · rw [hphase r hr,ht]
    · have h : L.y r i=L.y r j := by simpa [S,Law.separating] using hr
      rw [h,sub_self,zero_mul,zero_mul]
  rw [Finset.sum_congr rfl (fun r _ => hout r)] at hdf
  simp only [sub_mul,Finset.sum_sub_distrib] at hdf
  omega

#print axioms Law.positive_swap
end Zaremsky.QuarterArray
