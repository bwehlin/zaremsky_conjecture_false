import ZaremskyShortTwoFlats

namespace Zaremsky.ShortMaskBase
open Zaremsky.AffineBaseline Zaremsky.CubicOrthogonal Zaremsky.CubicSlices
open Zaremsky.MaskProjection Zaremsky.ProjectionRanks Zaremsky.ShortTwoFlats
open Zaremsky.GeneralPlane Zaremsky.VolumeForms Zaremsky.QuadraticWeight
open Zaremsky.CubicContractions Zaremsky.CubicNormalForm

variable {A : Type*} [AddCommGroup A] [Module Bit A] [Fintype A]

private theorem bit_ne (x : Bit) : x=0 ∨ x=1 := (by decide : ∀ z : Bit,z=0 ∨ z=1) x

omit [Module Bit A] [Fintype A] in
theorem linear_supported (q : A→Bit) (h : degree 1 q) :
    (∃ b,∀ x,q x=b) ∨ InHyperplane q := by
  obtain ⟨L,hL⟩ := derivative_additive_of_degree_one h 0
  have he (x : A) : L x=q x+q 0 := by simpa only [d,zero_add] using hL x
  by_cases hl : L=0
  · left
    refine ⟨q 0,fun x=>?_⟩
    have h := he x
    rw [hl,AddMonoidHom.zero_apply] at h
    have H : ∀ a b : Bit,0=a+b → a=b := by decide
    exact H _ _ h
  · exact Or.inr ⟨L,1+q 0,hl,fun x h=>by rw [he,h]⟩

omit [AddCommGroup A] [Module Bit A] in
private theorem constant_full (q : A→Bit) (h : ∀ x y,q x=q y) (hp : 0<weight q) :
    weight q=Fintype.card A := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
  have hx' := (Finset.mem_filter.mp hx).2
  have H (y : A) : q y=1 := (h y x).trans hx'
  simp [weight,H]

private theorem quadratic_not_minimum (q : A→Bit) (h : degree 2 q)
    (hFull : Function.Injective (evaluation q)) :
    4*weight q≠Fintype.card A := by
  classical
  intro hMin
  obtain ⟨B,hB⟩ := polar_of_degree_two h
  obtain ⟨a,_,hA,hI⟩ := min_coset q B hB hMin
  have hBne : B≠0 := by
    intro H
    have he : B.ker=⊤ := by rw [H]; simp
    rw [he,AddSubgroup.index_top] at hI
    omega
  have hF : ∃ y, B y≠0 := by
    by_contra! h
    apply hBne
    ext y z
    exact congrArg (fun K : A→+Bit=>K z) (h y)
  obtain ⟨y,hy⟩ := hF
  have H : ∃ z, B y z≠0 := by
    by_contra! h
    apply hy
    ext z
    exact h z
  obtain ⟨z,hz⟩ := H
  let ev : (A→+Bit)→+Bit := ⟨⟨fun f=>f z,rfl⟩,fun _ _=>rfl⟩
  let L := ev.comp B
  apply no_hyperplane q hFull
  refine ⟨L,L a,fun h=>hz (congrArg (fun f : A→+Bit=>f y) h),fun x hx=>?_⟩
  have hKer : B (x-a)=0 := (hA x).mp hx
  have h0 := congrArg ev hKer
  change L (x-a)=0 at h0
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

private theorem quadratic_six (q : A→Bit) (h : degree 2 q) (hN : Fintype.card A=64)
    (hf : Function.Injective (evaluation q)) (hp : 0<weight q) (hs : weight q<32) :
    weight q=24 ∨ weight q=28 := by
  have hgap := (weight_gap 6 hN q h hp).resolve_left (quadratic_not_minimum q h hf)
  let b := QuadraticWalsh.transform q (0 : A→+Bit)
  have hB := bias_eq q
  change b=_ at hB
  rw [hN] at hB
  have hb : 0<b ∧ b≤16 := by omega
  obtain ⟨P,hP⟩ := polar_of_degree_two h
  obtain ⟨k,hk⟩ := bias_power 6 hN q ⟨P,hP⟩ hb.1
  change b=(2:Int)^k at hk
  have hi : 0∈QuadraticWalsh.radical P := by simp [QuadraticWalsh.radical]
  have hpos := Finset.card_pos.mpr ⟨0,hi⟩
  have hEq := QuadraticWalsh.square_dichotomy q P hP hb.1 (0 : A→+Bit)
  simp only [AddMonoidHom.zero_apply,implies_true,ite_true,hN] at hEq
  change b^2=64*((QuadraticWalsh.radical P).card:Int) at hEq
  have hLarge : 3≤k := by
    by_cases h : 3≤k
    · exact h
    have he : b≤4 := by
      rw [hk]
      exact (pow_le_pow_right₀ (by decide : (1:Int)≤2) (show k≤2 by omega))
    have hh : b^2≤16 := by nlinarith [mul_nonneg (show 0≤4-b by omega) (show 0≤4+b by omega)]
    omega
  have hSmall : k≤4 := by
    by_cases h : k≤4
    · exact h
    have H : (2:Int)^5≤(2:Int)^k := pow_le_pow_right₀ (by decide) (by omega)
    rw [←hk] at H
    norm_num at H
    omega
  obtain h|h : k=3 ∨ k=4 := by omega
  · rw [h] at hk
    norm_num at hk
    right
    omega
  · rw [h] at hk
    norm_num at hk
    left
    omega

private def trip : Trip ≃+ Cube 3 where
  toFun x := ![x.1,x.2.1,x.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv x := rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl

private theorem cube_prod (a b c : Bit) (x : Trip) :
    LeadingForms.affineProduct ![a,b,c] (trip x) = (a+x.1)*(b+x.2.1)*(c+x.2.2) := by
  simp [LeadingForms.affineProduct,trip,Fin.prod_univ_succ,mul_assoc]
  rfl

private theorem cubic_two (q : A→Bit) (h : degree 3 q) (hN : Fintype.card A=128)
    (hf : Function.Injective (evaluation q)) (hp : 0<weight q) (hs : weight q<32) :
    TwoFlats 3 q := by
  rcases low_weight_classification q h hp (by omega) with hmin|hquad|htwo
  · exfalso
    obtain ⟨a,b,c,X,Y,Z,hsurj,he⟩ := hmin.2
    apply no_hyperplane q hf
    refine ⟨a,1-X,?_,?_⟩
    · obtain ⟨y,hy⟩ := hsurj (1,0,0)
      intro hz
      have H : a y=1 := congrArg Prod.fst hy
      rw [hz,AddMonoidHom.zero_apply] at H
      exact zero_ne_one H
    · intro y hy
      rw [he] at hy
      exact (by decide : ∀ a p x y : Bit,(a+p)*x*y=1 → p=1-a) _ _ _ _ hy
  · exfalso
    obtain ⟨L,c,Q,B,hl,_,_,_,he⟩ := hquad
    apply no_hyperplane q hf
    refine ⟨L,1-c,hl,fun x hx=>?_⟩
    rw [he] at hx
    exact (by decide : ∀ a b c : Bit,(a+b)*c=1 → b=1-a) _ _ _ hx
  · obtain ⟨a,b,c,d,e,f,U,V,W,X,Y,Z,hsurj,he⟩ := htwo
    let L := trip.toAddMonoidHom.comp (coords a b c)
    let M := trip.toAddMonoidHom.comp (coords d e f)
    have h : Function.Surjective (L.prod M) := by
      rintro ⟨x,y⟩
      obtain ⟨z,hz⟩ := hsurj (trip.symm x,trip.symm y)
      refine ⟨z,Prod.ext ?_ ?_⟩
      · change trip (coords a b c z)=x
        rw [show coords a b c z=trip.symm x from congrArg Prod.fst hz,trip.apply_symm_apply]
      · change trip (coords d e f z)=y
        rw [show coords d e f z=trip.symm y from congrArg Prod.snd hz,trip.apply_symm_apply]
    refine ⟨L,M,fun i=>1-(![U,V,W]:Cube 3) i,fun i=>1-(![X,Y,Z]:Cube 3) i,h,?_⟩
    intro z
    rw [he]
    have h₁ := cube_prod U V W (coords a b c z)
    have h₂ := cube_prod X Y Z (coords d e f z)
    change LeadingForms.affineProduct ![U,V,W] (L z)=(U+a z)*(V+b z)*(W+c z) at h₁
    change LeadingForms.affineProduct ![X,Y,Z] (M z)=(X+d z)*(Y+e z)*(Z+f z) at h₂
    rw [←h₁,←h₂,PureTop.product_indicator,PureTop.product_indicator]

/-- The small positive weights and rank bounds in a spanning binary
chart. Rank-seven and rank-eight masks also provide a high-multiplicity
projection direction. -/
theorem spanning_short (q : A→Bit) (ho : Orthogonal 3 q)
    (hf : Function.Injective (evaluation q)) (hp : 0<weight q) (hs : weight q<32) :
    let n := Module.finrank Bit A
    (n=4 ∧ weight q=16) ∨
    (n=6 ∧ (weight q=24 ∨ weight q=28)) ∨
    (n=7 ∧ weight q=28 ∧ ∃ t≠(0:A),12≤pairEnds q t) ∨
    (n=8 ∧ weight q=30 ∧ ∃ t≠(0:A),14≤pairEnds q t) := by
  let n := Module.finrank Bit A
  have hN : Fintype.card A=2^n := by rw [Module.card_eq_pow_finrank (K:=Bit) (V:=A),ZMod.card]
  obtain ⟨hd,hzero⟩ := BinaryDegreeDuality.dual q 3 ho
  have hn : 4≤n := by
    by_cases h : 4≤n
    · exact h
    have hz := hzero (show n≤3 by omega)
    rw [hz] at hp
    simp [weight] at hp
  have hD := hd (show 3<n by omega)
  change degree (n-1-3) q at hD
  have hB : n≤8 := by
    by_cases h : n≤8
    · exact h
    let k := n-4
    have hk : n=k+4 := by dsimp [k]; omega
    have hDeg : degree k q := by convert hD using 1
    have hweight : 2^(k-1)*weight q<Fintype.card A := by
      rw [hN,show n=(k-1)+5 by omega,pow_add]
      exact Nat.mul_lt_mul_of_pos_left (show weight q<2^5 from hs) (by positivity)
    rcases StrictMaskClassification.classify k (by dsimp [k]; omega) q hDeg hp hweight with hH|hT
    · exact (no_hyperplane q hf hH).elim
    · obtain ⟨L,M,_,_,hS,_⟩ := hT
      have hC := Fintype.card_le_of_surjective (L.prod M) hS
      rw [Fintype.card_prod,Fintype.card_pi_const,ZMod.card,←pow_add,hN] at hC
      have H : n<k+k := by dsimp [k]; omega
      exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) H) hC).elim
  change (n=4 ∧ _) ∨ (n=6 ∧ _) ∨ (n=7 ∧ _) ∨ (n=8 ∧ _)
  obtain h|h|h|h|h : n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by omega
  · left
    refine ⟨h,?_⟩
    rw [h] at hD hN
    exact (constant_full q hD hp).trans hN
  · exfalso
    rw [h] at hD hN
    rcases linear_supported q hD with hC|hH
    · obtain ⟨b,hb⟩ := hC
      have hW := constant_full q (fun x y=>(hb x).trans (hb y).symm) hp
      omega
    · exact no_hyperplane q hf hH
  · right; left
    rw [h] at hD hN
    exact ⟨h,quadratic_six q hD hN hf hp hs⟩
  · right; right; left
    rw [h] at hD hN
    obtain ⟨hw,ht⟩ := summarize_two q 3 (cubic_two q hD hN hf hp hs) (by decide)
      128 16 2 hN (by decide) (by decide)
    exact ⟨h,by omega,ht⟩
  · right; right; right
    rw [h] at hD hN
    have hT := (StrictMaskClassification.classify 4 (by decide) q hD hp (by norm_num at hN ⊢; omega)).resolve_left
      (no_hyperplane q hf)
    obtain ⟨hw,ht⟩ := summarize_two q 4 hT (by decide) 256 16 1 hN (by decide) (by decide)
    exact ⟨h,by omega,ht⟩

#print axioms spanning_short
end Zaremsky.ShortMaskBase
