import ZaremskyQuarterArray

namespace Zaremsky.QuarterArray
open scoped BigOperators

/-- If the normalized quarter law is not fully covered, at most six
coordinates lie on a good pair. -/
theorem Law.cover_gap (L : Law) :
    (∀ i, L.covered i) ∨ Nat.card {i // L.covered i} ≤ 6 := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_contra hn
  push_neg at hn
  let C := {i // L.covered i}
  let U := {i // ¬ L.covered i}
  let c : Int := Fintype.card C
  let p : Int := Fintype.card U
  have hc : 6<c := by dsimp [c,C]; exact_mod_cast hn.2
  have hp0 : 0<p := Fintype.card_pos_iff.mpr ⟨⟨hn.1.choose,hn.1.choose_spec⟩⟩ |> Int.natCast_pos.mpr
  have hpC : c+p=15 := by
    have h1 := Fintype.card_subtype_compl (fun i => L.covered i)
    have h2 := Fintype.card_subtype_le (fun i => L.covered i)
    rw [Fintype.card_fin] at h1 h2
    dsimp [c,p,C,U]
    omega
  have hp8 : p ≤ 8 := by omega
  have hx (i : C) : ∃ r, L.singleton r i := by
    obtain ⟨j,hj⟩ := i.property
    obtain ⟨r,hr,_⟩ := (L.good_singletons hj).1
    exact ⟨r,hr⟩
  let g (i : C) : Row := (hx i).choose
  have hg (i : C) : L.singleton (g i) i := (hx i).choose_spec
  have hginj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hne' : (b:Col) ≠ (a:Col) := fun e => hne (Subtype.ext e.symm)
    have ha := (hg a).2 b hne'
    rw [hab,(hg b).1] at ha
    contradiction
  let D : Finset Row := Finset.univ.image g
  let E : Finset Row := Finset.univ \ D
  let R := {r // r ∈ E}
  have hD : (D.card : Int)=c := by
    dsimp [D,c]
    rw [Finset.card_image_of_injective _ hginj,Finset.card_univ]
  have hE : (Fintype.card R : Int)=9+p := by
    have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ,Fintype.card_fin] at he
    change E.card+D.card=24 at he
    rw [Fintype.card_coe]
    omega
  have hsplit (f : Row → Int) : (∑ r : R, f r)+(∑ i : C, f (g i))=∑ r, f r := by
    have he := Finset.sum_sdiff (f:=f) (Finset.subset_univ D)
    change (∑ r ∈ E, f r)+(∑ r ∈ D, f r)=_ at he
    rw [Finset.sum_subtype E (fun _ => Iff.rfl),show (∑ r ∈ D, f r)=∑ i : C, f (g i) by
      exact Finset.sum_image (fun a _ b _ heq => hginj heq)] at he
    exact he
  let x (r : R) (i : U) := -L.y r i
  have hs (r : R) (i : U) : x r i=1 ∨ x r i= -1 := by
    rcases L.sign r i with h|h <;> simp [x,h]
  have hd (a : C) (i : U) : L.y (g a) i=1 :=
    (hg a).2 i (fun e => i.property (e ▸ a.property))
  have hf (i : U) : (∑ r, x r i)=11-p := by
    have hb := hsplit (fun r => L.y r i)
    simp only [hd,L.first,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hb
    change _ + c=4 at hb
    change (∑ r : R, -L.y r i)=_
    rw [Finset.sum_neg_distrib]
    omega
  have hq (i j : U) (hij : i≠j) : (∑ r, x r i*x r j)≤p-3 := by
    have hij' : (i:Col)≠j := fun h => hij (Subtype.ext h)
    obtain ⟨q,_,hq,qodd,hm⟩ := L.pairRange i j hij'
    have hnq : q≠5 := by
      intro he
      exact i.property ⟨j,hij',by omega⟩
    have hb := hsplit (fun r => L.y r i*L.y r j)
    simp only [hd,L.first,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hb
    change _+c=_ at hb
    simpa only [x,neg_mul_neg] using (show (∑ r : R, L.y r i*L.y r j)≤p-3 by omega)
  have ht (i j k : U) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
      (∑ r, x r i*x r j*x r k)=15-p := by
    have hb := hsplit (fun r => L.y r i*L.y r j*L.y r k)
    rw [L.triple i j k (fun e => hij (Subtype.ext e))
      (fun e => hik (Subtype.ext e)) (fun e => hjk (Subtype.ext e))] at hb
    simp only [hd,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hb
    change _+c=0 at hb
    change (∑ r : R, (-L.y r i)*(-L.y r j)*(-L.y r k))=_
    simp only [neg_mul_neg]
    simp only [mul_neg,Finset.sum_neg_distrib]
    omega
  by_cases h1 : p=1
  · let u : U := ⟨hn.1.choose,hn.1.choose_spec⟩
    have hu (r : R) : L.y r u = -1 := by
      have hz (r' : R) : 0 ≤ 1-x r' u := by rcases hs r' u with h|h <;> omega
      have he : (∑ r':R, (1-x r' u))=0 := by
        simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,hf,hE]
        omega
      have hb := Finset.single_le_sum (fun r' _ => hz r') (Finset.mem_univ r)
      rw [he] at hb
      change 1-(-L.y r u) ≤ 0 at hb
      rcases L.sign r u with h|h <;> omega
    haveI : Nonempty C := Fintype.card_pos_iff.mp (by omega)
    let a : C := Classical.arbitrary C
    have hneg (f : Col → Int) :
        (∑ i : C, (if (i:Col)=(a:Col) then -f i else f i)) = (∑ i : C, f i)-2*f a := by
      rw [←Finset.sum_erase_add (Finset.univ : Finset C) _ (Finset.mem_univ a)]
      have he : (∑ i ∈ (Finset.univ : Finset C).erase a,
          (if (i:Col)=(a:Col) then -f i else f i)) = ∑ i ∈ (Finset.univ : Finset C).erase a, f i := by
        apply Finset.sum_congr rfl
        intro i hi
        exact if_neg (fun h => (Finset.mem_erase.mp hi).1 (Subtype.ext h))
      rw [he,if_pos rfl]
      have hh : (∑ i ∈ (Finset.univ : Finset C).erase a, f i) + f a = (∑ i : C, f i) := Finset.sum_erase_add (Finset.univ : Finset C) (fun i => f i) (Finset.mem_univ a)
      omega
    have hremoved : (∑ i : C, L.y (g i) a)=c-2 := by
      calc
        _ = ∑ i : C, if (i:Col)=(a:Col) then (-(1:Int)) else 1 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases he : (i:Col)=(a:Col)
          · rw [←he,if_pos rfl,(hg i).1]
          · exact ((hg i).2 a (Ne.symm he)).trans (if_neg he).symm
        _ = _ := by
          rw [hneg (fun _ => 1)]
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,c]
    have hm := hsplit (fun r => L.y r a)
    rw [hremoved,L.first] at hm
    have hab := hsplit (fun r => L.y r u*L.y r a)
    simp only [hu,neg_one_mul,Finset.sum_neg_distrib,hd,one_mul,hremoved] at hab
    exact u.property ⟨a,(fun e => u.property (e ▸ a.property)),by omega⟩
  · have hU : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i,j,hij⟩ := exists_pair_ne U
    have hh (r : R) : x r i+x r j-1≤x r i*x r j := by
      rcases hs r i with h|h <;> rcases hs r j with h'|h' <;> norm_num [h,h']
    have hb := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => hh r)
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,hf,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,hE] at hb
    have h4 : 4≤p := by have := hq i j hij; omega
    exact CoveredMoments.gap x p ⟨h4,hp8⟩ rfl hE hs hf hq ht

#print axioms Law.cover_gap
end Zaremsky.QuarterArray
