import ZaremskyTailProjection
import ZaremskyTailScalar
import ZaremskySparseBaseline

namespace Zaremsky.TailContainer
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailProjection

abbrev V := Fin 14 → Bit

def encodeBool (a : Bit) : Bool := decide (a=1)
def encode (v : V) : Label :=
  ⟨List.ofFn (fun i => encodeBool (v i)),by
    have h := mem_words_of_length (List.ofFn (fun i => encodeBool (v i)))
    simpa only [List.length_ofFn,labels] using h⟩

theorem encode_inj : Function.Injective encode := by
  intro v w h
  have h' : List.ofFn (fun i => encodeBool (v i)) = List.ofFn (fun i => encodeBool (w i)) :=
    congrArg (fun a : Label => a.val) h
  have he := List.ofFn_injective h' 
  have hb : Function.Injective encodeBool := by
    change ∀ x y, encodeBool x = encodeBool y → x=y
    decide
  exact funext (fun i => hb (congrFun he i))

theorem encode_zero : (encode 0).val = FlatRemoval.origin := by
  change List.ofFn (fun _ : Fin 14 => encodeBool 0) = _
  rfl

theorem encode_add (v w : V) :
    (encode (v+w)).val = xorWord (encode v).val (encode w).val := by
  change List.ofFn _ = xorWord (List.ofFn _) (List.ofFn _)
  rw [SparseBaseline.xor_ofFn]
  apply congrArg List.ofFn
  funext i
  have h : ∀ a b : Bit, encodeBool (a+b) = xor (encodeBool a) (encodeBool b) := by decide
  exact h _ _

def full : IndexedFlat V := ⟨⟨FlatRemoval.origin,FlatRemoval.origin_mem⟩,
  encode,encode_zero,encode_add,encode_inj⟩

private theorem card_kernel_ge {B : Type*} [AddCommGroup B] [Fintype B]
    (φ : V →+ B) [Fintype φ.ker] (hb : Fintype.card B = 1024) :
    16 ≤ Fintype.card φ.ker := by
  classical
  let rep (b : B) : V := if h : ∃ v, φ v=b then Classical.choose h else 0
  have hrep (v : V) : φ (rep (φ v)) = φ v := by
    unfold rep
    rw [dite_eq_left (show ∃ w, φ w = φ v from ⟨v,rfl⟩)]
    exact Classical.choose_spec (show ∃ w, φ w = φ v from ⟨v,rfl⟩)
  let toPair (v : V) : φ.ker × B :=
    (⟨v - rep (φ v),by change φ (v-rep (φ v)) = 0; rw [map_sub,hrep,sub_self]⟩,φ v)
  have hinj : Function.Injective toPair := by
    intro v w h
    have he : φ v = φ w := congrArg Prod.snd h
    have he' : v - rep (φ v) = w-rep (φ w) :=
      congrArg (fun z : φ.ker × B => z.1.val) h
    rw [he] at he'
    exact sub_left_inj.mp he'
  have h := Fintype.card_le_of_injective toPair hinj
  have hv : Fintype.card V = 16384 := by
    change Fintype.card (Fin 14 → Bit) = _
    rw [Fintype.card_pi_const,ZMod.card]
    decide
  rw [Fintype.card_prod,hb,hv] at h
  omega

private theorem sum_compl_card [DecidableEq Label] (top : Finset Label) (hc : top.card = 11)
    (base : Label) (hb : base ∈ top) :
    Fintype.card (↥(top.erase base) → Bit) = 1024 := by
  have he : (top.erase base).card = 10 := by rw [Finset.card_erase_of_mem hb,hc]
  rw [Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_coe,he,ZMod.card]
  decide

noncomputable def twist (t : Label) (f : Word → Int) (x : Word) : Int := χ t.val x * f x

theorem walsh_twist (t : Label) (f : Word → Int) (a : Label) :
    walsh (twist t f) a.val = walsh f (xorEquiv t a).val := by
  unfold walsh
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  change χ t.val x * f x * χ a.val x = f x * χ (xorWord a.val t.val) x
  rw [chi_xorWord _ _ _ ((mem_words_length a.property).trans (mem_words_length t.property).symm)]
  ac_rfl

theorem twist_parity (t : Label) (f : Word → Int)
    (h : ∀ a ∈ labels, f a % 2 = w a % 2) :
    ∀ a ∈ labels, twist t f a % 2 = w a % 2 := by
  intro a ha
  unfold twist χ
  have hh := h a ha
  cases dot t.val a <;> simp [sgn] <;> omega

/-- Every eleven frequencies sit in a coset of the annihilator of a
linear group of at least sixteen translations. The complement keeps
at least 15/64 of squared mass, in normalized units. -/
theorem container_tail_raw (f : Word → Int) (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (top : Finset Label) (hc : top.card = 11) :
    ∃ out : Finset Label, Disjoint top out ∧
      62914560 ≤ ∑ a ∈ out, walsh f a.val ^ 2 := by
  classical
  obtain ⟨base,hbase⟩ : top.Nonempty := Finset.card_pos.mp (by omega)
  let K := ↥(top.erase base)
  let c (j : K) := probe full (xorEquiv base j.val).val
  let φ : V →+ (K → Bit) :=
    { toFun := fun v j => c j v
      map_zero' := funext (fun j => map_zero (c j))
      map_add' := fun v w => funext (fun j => map_add (c j) v w) }
  let : Fintype φ.ker := Fintype.ofFinite _
  let A : IndexedFlat φ.ker :=
    ⟨full.center,fun v => encode v.val,encode_zero,
      fun v w => encode_add v.val w.val,fun _ _ h => Subtype.ext (encode_inj h)⟩
  have hcK : 16 ≤ Fintype.card φ.ker := card_kernel_ge φ (sum_compl_card top hc base hbase)
  have hA (j : Label) (hj : j ∈ top) : probe A (xorEquiv base j).val = 0 := by
    by_cases he : j = base
    · subst j
      have hzero : (xorEquiv base base).val = FlatRemoval.origin := by
        change xorWord base.val base.val = FlatRemoval.origin
        have hh (t : Word) : xorWord t t = List.replicate t.length false := by
          induction t with
          | nil => rfl
          | cons b t ih => cases b <;> simp [xorWord,ih,List.replicate_succ]
        rw [hh,mem_words_length base.property]
        rfl
      rw [hzero]
      ext p
      change toBit (dot FlatRemoval.origin (A.shift p).val) = 0
      have hh : χ FlatRemoval.origin (A.shift p).val = 1 :=
        (chi_symm _ _).trans (FlatRemoval.chi_origin _)
      unfold χ at hh
      cases hd : dot FlatRemoval.origin (A.shift p).val <;> simp_all [toBit,sgn]
    · let j' : K := ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩⟩
      ext v
      have h := congrFun (show φ v.val = 0 from v.property) j'
      exact h
  let out := (outside A).image (xorEquiv base)
  have hDis : Disjoint top out := by
    apply Finset.disjoint_left.mpr
    intro j hj hOut
    obtain ⟨a,ha,hj'⟩ := Finset.mem_image.mp hOut
    have he : a = xorEquiv base j := by
      have h := congrArg (xorEquiv base).symm hj'
      rw [Equiv.symm_apply_apply] at h
      exact h
    rw [outside,Finset.mem_filter] at ha
    exact ha.2 (he ▸ hA j hj)
  refine ⟨out,hDis,?_⟩
  have h := affine_tail_from_large_annihilator A (twist base f) (twist_parity base f hpar) hcK
  simp only [walsh_twist] at h
  rwa [show (∑ a ∈ outside A, walsh f (xorEquiv base a).val ^ 2) =
    ∑ a ∈ out, walsh f a.val ^ 2 by
      unfold out
      rw [Finset.sum_image (fun x _ y _ h => (xorEquiv base).injective h)]] at h

/-- The odd mask has normalized mass less than four for raw step k
at most 256. This only uses parity and diagonal six, not the caps. -/
theorem odd_mask_mass_lt_four (f : Word → Int) (rawCount : Label → Int)
    (k : Int) (hk : 0 < k) (hk' : k ≤ 256)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hscale : ∀ a : Label, walsh f a.val = k * rawCount a) :
    k * ((Finset.univ.filter (fun a => rawCount a % 2 = 1)).card : Int) < 65536 := by
  classical
  let r (a : Label) : Prop := rawCount a % 2 = 1
  let a : ℚ := (k : ℚ) / 16384
  let ν (x : Label) : ℚ := (walsh f x.val : ℚ) / 16384
  let z (x : Label) : ℚ := ν x - (if r x then a else 0)
  let : DecidablePred r := fun _ => inferInstance
  have hkQ : (0:ℚ) < k := by exact_mod_cast hk
  have ha : 0 ≤ a := by dsimp [a]; exact div_nonneg hkQ.le (by decide)
  have ha' : a ≤ 1 / 64 := by
    have h : (k : ℚ) ≤ 256 := by exact_mod_cast hk'
    dsimp only [a]
    linarith
  have hν (x : Label) : ν x = a * (rawCount x : ℚ) := by
    simp only [ν,a,hscale,Int.cast_mul]
    ring
  have hz (x : Label) : 0 ≤ z x := by
    have h := hpos x.val x.property
    rw [hscale] at h
    have hn : 0 ≤ rawCount x := nonneg_of_mul_nonneg_right h hk
    have hN : (0:ℚ) ≤ rawCount x := by exact_mod_cast hn
    by_cases he : r x
    · have hp : rawCount x % 2 = 1 := he
      have hs : (1:ℚ) ≤ rawCount x := by exact_mod_cast (show 1 ≤ rawCount x by omega)
      simp only [z,hν,ite_eq_left he]
      have hh := mul_le_mul_of_nonneg_left hs ha
      linarith
    · simp only [z,hν,ite_eq_right he,sub_zero]
      exact mul_nonneg ha hN
  have hE (x : Label) : (if r x then a else 0) + z x = ν x := by simp [z]
  have hMass : (∑ x : Label, ν x) = 6 := by
    have h := total_raw_mass_diagonal f
    change S labels (walsh f) = 16384 * f FlatRemoval.origin at h
    rw [h0] at h
    have hh : (∑ x : Label, walsh f x.val) = 98304 := by
      rw [sum_labels (walsh f)]
      exact h
    simp only [ν,div_eq_mul_inv,← Finset.sum_mul,← Int.cast_sum,hh]
    norm_num
  have H := TailScalar.odd_mass_lt_four Finset.univ
    (show 11 ≤ (Finset.univ : Finset Label).card by
      rw [Finset.card_univ,nat_card_label]; decide) r z a ha ha'
    (fun x _ => hz x) (by simp only [hE,hMass]) (by
      intro top _ hc
      obtain ⟨out,hd,hl⟩ := container_tail_raw f hpar top hc
      refine ⟨out,Finset.subset_univ _,hd,?_⟩
      simp only [hE,ν,div_pow]
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      have hh : (62914560:ℚ) ≤ ∑ x ∈ out, (walsh f x.val : ℚ)^2 := by exact_mod_cast hl
      norm_num only [show (16384:ℚ)^2 = 268435456 by norm_num]
      linear_combination hh / 268435456)
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at H
  have h : (↑((Finset.univ.filter r).card) : ℚ) * (k : ℚ) < 65536 := by
    change (↑((Finset.univ.filter r).card) : ℚ) * ((k : ℚ)/16384) < 4 at H
    linarith
  rw [mul_comm] at h
  exact_mod_cast h

theorem denominator_eleven_mask_small (f : Word → Int) (rawCount : Label → Int)
    (h0 : f FlatRemoval.origin = 6)
    (hpar : ∀ a ∈ labels, f a % 2 = w a % 2)
    (hpos : ∀ a ∈ labels, 0 ≤ walsh f a)
    (hscale : ∀ a : Label, walsh f a.val = 8 * rawCount a) :
    (Finset.univ.filter (fun a => rawCount a % 2 = 1)).card < 8192 := by
  have h := odd_mask_mass_lt_four f rawCount 8 (by decide) (by decide) h0 hpar hpos hscale
  omega

#print axioms denominator_eleven_mask_small
#print axioms odd_mask_mass_lt_four
#print axioms container_tail_raw
end Zaremsky.TailContainer
