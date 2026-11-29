import ZaremskyCenterMoments

namespace Zaremsky.CenterObstructions
open scoped BigOperators
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.CubicSlices
open Zaremsky.ProjectionRanks Zaremsky.AffineEvaluationRank Zaremsky.OddProjection
open Zaremsky.CenterMoments Zaremsky.QuadraticWeight Zaremsky.MaskProjection
open Zaremsky.OrthogonalCharts Zaremsky.PureTop Zaremsky.ShortTwoFlats

variable {A : Type*} [AddCommGroup A] [Module Bit A] [Fintype A]

theorem no_ten (q : A→Bit) (hO : Orthogonal 2 q)
    (hRank : Module.finrank Bit A≤4) (hW : weight q=10) : False := by
  classical
  let k := Module.finrank Bit A
  have hC : Fintype.card A=2^k := by rw [Module.card_eq_pow_finrank (K:=Bit) (V:=A),ZMod.card]
  have hB : 10≤2^k := by
    have h := Finset.card_le_univ (Finset.univ.filter (fun x=>q x=1))
    change weight q≤Fintype.card A at h
    rwa [hW,hC] at h
  have hk : k=4 := by
    by_cases h : k=4
    · exact h
    have hr : k≤3 := by change k≤4 at hRank; omega
    have H : 2^k≤(2:Nat)^3 := Nat.pow_le_pow_right (by decide) hr
    omega
  have hD := (BinaryDegreeDuality.dual q 2 hO).1 (show 2<k by omega)
  change degree (k-1-2) q at hD
  rw [hk] at hD hC
  obtain ⟨L,hL⟩ := derivative_additive_of_degree_one hD 0
  have he (x : A) : L x=q x+q 0 := by simpa only [d,zero_add] using hL x
  have hSet : (Finset.univ.filter (fun x=>q x=1)) =
      (Finset.univ.filter (fun x=>L x=1+q 0)) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,he]
    exact (by decide : ∀ a b : Bit,(a=1 ↔ a+b=1+b)) _ _
  by_cases h : L=0
  · rw [h] at hSet
    have H : 0=1+q 0 ∨ 0≠1+q 0 := em (0=1+q 0)
    rcases H with H|H
    · simp [AddMonoidHom.zero_apply,H] at hSet
      have hC' := congrArg Finset.card (Finset.filter_true_of_mem (s := Finset.univ) (fun x _ => hSet x))
      change weight q=(Finset.univ:Finset A).card at hC'
      rw [Finset.card_univ,hC,hW] at hC'
      contradiction
    · simp [AddMonoidHom.zero_apply,H] at hSet
      have hC' := congrArg Finset.card (Finset.filter_false_of_mem (s := Finset.univ) (fun x _ => @hSet x))
      change weight q=0 at hC'
      omega
  · obtain ⟨a,ha⟩ := AffineSection.surjective_bit L h 1
    have hS : Function.Surjective L := by
      intro b
      have hb : ∀ z : Bit,z=0 ∨ z=1 := by decide
      rcases hb b with rfl|rfl
      · exact ⟨0,map_zero L⟩
      · exact ⟨a,ha⟩
    have hh := fiber_card L hS (1+q 0)
    rw [←hSet,ZMod.card,hC] at hh
    change weight q*2=16 at hh
    omega

private theorem transfer_small (q : A→Bit) (a : A) (ha : q a=1)
    (hr : affineRank q≤5) (hO : Orthogonal 2 q) (hW : weight q=10) : False := by
  classical
  let W := directions q a
  let : Fintype W := Fintype.ofFinite W
  have hR : affineRank q=Module.finrank Bit W+1 := evaluation_rank q a ha
  have he := restrict 2 q hO a W.subtype Subtype.val_injective (span_support q a)
  have hC := chart_weight q a W.subtype Subtype.val_injective (span_support q a)
  exact no_ten _ he (by omega) (hC.symm.trans hW)

omit [AddCommGroup A] [Module Bit A] in
private theorem sum_centers (p : A×Bit→Bit) (f : A→Bit) :
    (∑ x : Center p,f x.val)=∑ x : A,double p x*f x := by
  classical
  rw [←Finset.sum_subtype (Finset.univ.filter (fun x=>double p x=1)) (by intro a; simp)]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  have hb : ∀ z : Bit,z=0 ∨ z=1 := by decide
  rcases hb (double p x) with h'|h' <;> simp [h']

theorem no_ten_centers {r : A→Bit} {t : A} (s : Step r t) (hj : s.j=10) (hv : s.v=5) : False := by
  classical
  let q := double s.patch
  have hW : weight q=10 := s.centers.trans hj
  have hBudget := s.center_budget
  change affineRank q+s.v≤s.j at hBudget
  have hRank : affineRank q≤5 := by omega
  have hG := gram_zero s.patch s.patched_orth s.patch_spans (by
    rw [←s.projected,←s.normal_dim]
    exact (by omega : affineRank q≤s.v))
  have ho : Orthogonal 2 q := by
    apply BinaryDegreeDuality.quadratic_of_moments
    intro l k c d
    have h := hG (l,c) (k,d)
    have he := sum_centers s.patch (fun x=>(l x+c)*(k x+d))
    exact he.symm.trans h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight q by omega)
  exact transfer_small q a (Finset.mem_filter.mp ha).2 hRank ho hW

omit [AddCommGroup A] [Module Bit A] in
private theorem product_sum (f : A×Bit→Bit) :
    (∑ x,f x)=∑ a : A,(f (a,0)+f (a,1)) := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  have h : (Finset.univ : Finset Bit)={0,1} := by
    ext b
    exact (by decide : ∀ b : Bit,b∈Finset.univ ↔ b∈({0,1}:Finset Bit)) b
  rw [h,Finset.sum_insert (by decide),Finset.sum_singleton]

private theorem lift_quadratic (f : A→Bit) (ho : Orthogonal 2 f) :
    Orthogonal 3 (fun x : A×Bit=>f x.1) := by
  intro g hg
  let i : A→+ (A×Bit) := (LinearMap.inl Bit A Bit).toAddMonoidHom
  have H := degree_affine_pull 2 (hg (0,1)) i 0
  have hD : degree 2 (fun x : A=>g (x,0)+g (x,1)) := by
    have he : (fun x : A=>CubicSlices.d (0,1) g (0+i x)) =
        (fun x : A=>g (x,0)+g (x,1)) := by
      funext a
      change g ((0+(a,0))+(0,1))+g (0+(a,0))=_
      rw [zero_add,show ((a,0)+(0,1):A×Bit)=(a,1) from Prod.ext (add_zero a) (zero_add 1),add_comm]
    rwa [he] at H
  rw [product_sum]
  simpa only [mul_add] using ho _ hD

private theorem xor_orth {B : Type*} [AddCommGroup B] [Fintype B]
    (f g : B→Bit) (n : Nat) (hf : Orthogonal n f) (hg : Orthogonal n g) :
    Orthogonal n (fun x=>f x+g x) := by
  intro l hl
  simp only [add_mul,Finset.sum_add_distrib,hf l hl,hg l hl,add_zero]

/-- The rank-four normal code on nine paired centers would let
us delete a cubic-orthogonal sixteen-point patch at weight 34.
The resulting weight 18 is impossible. -/
theorem no_nine_centers {r : A→Bit} {t : A} (s : Step r t) (hs : weight r=34)
    (hj : s.j=9) (hv : s.v=4) : False := by
  classical
  let p := s.patch
  let q := double p
  have hQ : weight q=9 := s.centers.trans hj
  have hB := s.center_budget
  change affineRank q+s.v≤s.j at hB
  have hRank : affineRank q≤5 := by omega
  have hCard : Fintype.card (Center p)=9 := by
    rw [Fintype.card_subtype]
    exact hQ
  have hOne : (Fintype.card (Center p):Bit)=1 := by rw [hCard]; decide
  have hGram := gram_one p s.patched_orth s.patch_spans (by
    change affineRank q≤Module.finrank Bit ↥(LinearMap.ker (evaluation (odd s.patch)))+1
    rw [←s.projected,←s.normal_dim]
    omega) (by rw [hCard])
  let u : s.B := ∑ x : Center p,x.val
  let q' (x : s.B) : Bit := q x+(if x=u then 1 else 0)
  have hSum (f : Affine s.B) : (∑ x : Center p,value f x.val)=value f u := by
    simp only [value,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hOne,one_mul]
    rw [map_sum]
  have hO : Orthogonal 2 q' := by
    apply BinaryDegreeDuality.quadratic_of_moments
    intro l k c d
    let f (x : s.B) := (l x+c)*(k x+d)
    change (∑ x,(q x+(if x=u then 1 else 0))*f x)=0
    have hP : (∑ x : s.B,(if x=u then 1 else 0)*f x)=f u := by
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp only [add_mul,Finset.sum_add_distrib,hP]
    rw [←sum_centers p f]
    have h := hGram (l,c) (k,d)
    rw [hSum,hSum] at h
    change (∑ x : Center p,f x.val)=f u at h
    rw [h,CubicNormalForm.binary_add_self]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<weight q by omega)
  have hA : q a=1 := (Finset.mem_filter.mp ha).2
  let W := directions q a
  let : Fintype W := Fintype.ofFinite W
  have hN : Module.finrank Bit W≤4 := by
    have h := evaluation_rank q a hA
    change affineRank q=Module.finrank Bit W+1 at h
    omega
  have hUW : u-a∈W := by
    have h (x : Center p) : x.val-a∈W := Submodule.subset_span ⟨x.val,x.property,rfl⟩
    have h' := W.sum_mem (fun x (_ : x∈Finset.univ)=>h x)
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul Bit,hOne,one_smul] at h'
    exact h'
  have hU : q u=1 := by
    rcases (by decide : ∀ z : Bit,z=0 ∨ z=1) (q u) with hu|hu
    · exfalso
      have hCover (x : s.B) (hx : q' x=1) : ∃ y,a+W.subtype y=x := by
        by_cases hh : x=u
        · subst x
          exact ⟨⟨u-a,hUW⟩,by change a+(u-a)=u; rw [add_comm,sub_add_cancel]⟩
        · have he : q x=1 := by simpa only [q',ite_eq_right hh,add_zero] using hx
          exact span_support q a x he
      have hRes := restrict 2 q' hO a W.subtype Subtype.val_injective hCover
      have hC := chart_weight q' a W.subtype Subtype.val_injective hCover
      have hw : weight q'=10 := by
        have he : ones q'=insert u (ones q) := by
          ext x
          rw [ones_mem,Finset.mem_insert,ones_mem]
          by_cases h : x=u
          · subst x; simp [q',hu]
          · simp [q',h]
        have hu' : u∉ones q := fun h=>by have H := (ones_mem _ _).mp h; rw [hu] at H; contradiction
        rw [←card_ones,he,Finset.card_insert_of_notMem hu',card_ones,hQ]
      exact no_ten _ hRes hN (hC.symm.trans hw)
    · exact hu
  have hErase : ones q'= (ones q).erase u := by
    ext x
    rw [ones_mem,Finset.mem_erase,ones_mem]
    by_cases h : x=u
    · subst x
      simp [q',hU,show (1:Bit)+1=0 by decide]
    · simp [q',h]
  have h8 : weight q'=8 := by
    rw [←card_ones,hErase,Finset.card_erase_of_mem ((ones_mem _ _).mpr hU),card_ones,hQ]
  let g (x : s.B×Bit) := q' x.1
  have hg : Orthogonal 3 g := lift_quadratic q' hO
  have hs' : weight p=34 := by
    have h := OddProjection.size p
    rw [←s.projected,s.centers,←s.size,hs] at h
    exact h
  have hwg : weight g=16 := by
    have h := OddProjection.size g
    have hZ : odd g=0 := by funext x; change q' x+q' x=0; exact CubicNormalForm.binary_add_self _
    have hD : double g=q' := by
      funext x
      change q' x*q' x=q' x
      exact (by decide : ∀ z : Bit,z*z=z) _
    rw [hZ,hD,h8] at h
    have hz : weight (0:s.B→Bit)=0 := by simp [weight]
    rw [hz] at h
    exact h
  have hSub : ones g⊆ones p := by
    intro x hx
    have h' := (ones_mem _ _).mp hx
    change q' x.1=1 at h'
    have hc : q x.1=1 := by
      have H := (ones_mem _ _).mpr h'
      rw [hErase] at H
      exact (ones_mem _ _).mp (Finset.mem_erase.mp H).2
    change p (x.1,0)*p (x.1,1)=1 at hc
    have hd := (by decide : ∀ b c : Bit,b*c=1 → b=1 ∧ c=1) _ _ hc
    rw [ones_mem]
    rcases (by decide : ∀ b : Bit,b=0 ∨ b=1) x.2 with h|h
    · have H : x=(x.1,0) := Prod.ext rfl h
      rw [H]; exact hd.1
    · have H : x=(x.1,1) := Prod.ext rfl h
      rw [H]; exact hd.2
  let z (x : s.B×Bit) := p x+g x
  have hw := weight_xor p g
  rw [Finset.inter_eq_right.mpr hSub,card_ones,hs',hwg] at hw
  change weight z+2*16=34+16 at hw
  have hZ := ShortMaskRanks.short z (xor_orth p g 3 s.patched_orth hg) (by omega) (by omega)
  rcases hZ with h|h|h|h <;> omega

#print axioms no_ten_centers
#print axioms no_nine_centers
end Zaremsky.CenterObstructions
