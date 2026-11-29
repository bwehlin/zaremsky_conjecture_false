import ZaremskyChainCone

namespace Zaremsky.Simplicial.FiniteSupport

variable {V W : Type} {K : Complex V} {L : Complex W}

noncomputable section
open scoped BigOperators
local instance (priority := low) (T : Type) : DecidableEq T := Classical.decEq T

def faceZero (K : Complex V) : K.Face 0 := ⟨∅,K.empty,rfl⟩
instance : Subsingleton (K.Face 0) :=
  ⟨fun a b => Subtype.ext ((Finset.card_eq_zero.mp a.property.2).trans
    (Finset.card_eq_zero.mp b.property.2).symm)⟩

theorem extend_support {s : Finset W} (h : K.Face n → Chain L m)
    (x : Chain K n) (hx : ∀ a, x a ≠ 0 → Supported s (h a)) :
    Supported s (extend h x) := by
  classical
  conv in extend h x => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  apply supported_sum
  intro a ha
  rw [extend_single]
  intro b hb
  apply hx a (Finsupp.mem_support_iff.mp ha)
  intro he
  exact hb (by simp [Finsupp.smul_apply, he])

structure ChainMap (K : Complex V) (L : Complex W) where
  app : ∀ n, Chain K n →+ Chain L n
  comm : ∀ n, (app n).comp (d K n) = (d L n).comp (app (n+1))

theorem ChainMap.comm_apply (f : ChainMap K L) (n : Nat) (x : Chain K (n+1)) :
    f.app n (d K n x) = d L n (f.app (n+1) x) :=
  DFunLike.congr_fun (f.comm n) x

def simplicialChainMap (f : Map K L) : ChainMap K L := ⟨push f,push_comm f⟩

def ChainMap.comp {U : Type} {M : Complex U} (g : ChainMap L M) (f : ChainMap K L) :
    ChainMap K M where
  app n := (g.app n).comp (f.app n)
  comm n := by
    ext x c y
    simp only [AddMonoidHom.comp_apply]
    rw [f.comm_apply,g.comm_apply]

structure Carrier (K : Complex V) (L : Complex W) where
  obj : Finset V → Finset W
  mono : ∀ {s t}, K.face t → s ⊆ t → obj s ⊆ obj t
  fill : ∀ s, K.face s → s.Nonempty → ∀ n (x : Chain L n),
    Supported (obj s) x → Cycle x → ∃ y : Chain L (n+1), Supported (obj s) y ∧ d L n y=x

def Carried (C : Carrier K L) (f : ChainMap K L) : Prop :=
  ∀ n (a : K.Face n) (c : Bit), Supported (C.obj a.val) (f.app n (Finsupp.single a c))

def homResidual (f g : ChainMap K L) (n : Nat)
    (h : Chain K n →+ Chain L (n+1)) : Chain K (n+1) →+ Chain L (n+1) :=
  f.app (n+1) + g.app (n+1) + h.comp (d K n)

@[simp] theorem homResidual_apply (f g : ChainMap K L) (n : Nat)
    (h : Chain K n →+ Chain L (n+1)) (x : Chain K (n+1)) :
    homResidual f g n h x = f.app (n+1) x + g.app (n+1) x + h (d K n x) := rfl

theorem add_self_chain (x : Chain K n) : x+x=0 := by
  rw [← two_nsmul,← Nat.cast_smul_eq_nsmul Bit,show ((2:Nat):Bit)=0 by decide,zero_smul]

theorem dd_apply (n : Nat) (x : Chain K (n+2)) : d K n (d K (n+1) x) = 0 :=
  DFunLike.congr_fun (dd K n) x

theorem extend_identity {X : Type} [AddCommMonoid X] [Module Bit X]
    (h : Chain K n →+ X) : extend (fun a => h (basis a)) = h := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  rw [extend_single]
  have H : ∀ a : Bit, a=0 ∨ a=1 := by decide
  obtain (hc | hc) := H c
  · simp [hc]
  · simp [hc,basis]

theorem push_carried (C : Carrier K L) (f : Map K L)
    (hf : ∀ s, K.face s → s.image f.toFun ⊆ C.obj s) :
    Carried C (simplicialChainMap f) := by
  intro n a c b hb
  change push f n (Finsupp.single a c) b ≠ 0 at hb
  rw [push_single] at hb
  by_cases he : a.val.image f.toFun = b.val
  · rw [← he]
    exact hf _ a.property.1
  · simp [he] at hb

def Controls (C : Carrier K L) (n : Nat) (h : Chain K n →+ Chain L (n+1)) : Prop :=
  ∀ (a : K.Face n) (c : Bit), Supported (C.obj a.val) (h (Finsupp.single a c))

private theorem residual_support (C : Carrier K L) (f g : ChainMap K L)
    (hf : Carried C f) (hg : Carried C g) (n : Nat) (h : Chain K n →+ Chain L (n+1))
    (hh : Controls C n h) (a : K.Face (n+1)) (c : Bit) :
    Supported (C.obj a.val) (homResidual f g n h (Finsupp.single a c)) := by
  rw [homResidual_apply]
  apply supported_add (supported_add (hf _ _ _) (hg _ _ _))
  rw [d_single,map_sum]
  apply supported_sum
  intro x _
  exact supported_mono (hh (erase a x) c) (C.mono a.property.1 (Finset.erase_subset _ _))

private theorem residual_cycle_zero (f g : ChainMap K L) (h0 : f.app 0 = g.app 0)
    (x : Chain K 1) :
    Cycle (homResidual f g 0 0 x) := by
  change d L 0 _ = 0
  simp only [homResidual_apply,AddMonoidHom.zero_apply,add_zero,map_add,
    ← f.comm_apply,← g.comm_apply,h0,add_self_chain]

private theorem residual_cycle_succ (f g : ChainMap K L) (n : Nat)
    (h : Chain K n →+ Chain L (n+1)) (j : Chain K (n+1) →+ Chain L (n+2))
    (hj : ∀ x, d L (n+1) (j x) = homResidual f g n h x) (x : Chain K (n+2)) :
    Cycle (homResidual f g (n+1) j x) := by
  change d L (n+1) _ = 0
  simp only [homResidual_apply,map_add,← f.comm_apply,← g.comm_apply,hj,dd_apply,map_zero,add_zero,
    add_self_chain]

private theorem next_control (C : Carrier K L) (f g : ChainMap K L)
    (hf : Carried C f) (hg : Carried C g) (n : Nat) (h : Chain K n →+ Chain L (n+1))
    (hh : Controls C n h) (hc : ∀ a : K.Face (n+1), Cycle (homResidual f g n h (basis a))) :
    ∃ j : Chain K (n+1) →+ Chain L (n+2), Controls C (n+1) j ∧
      ∀ x, d L (n+1) (j x) = homResidual f g n h x := by
  have H' (a : K.Face (n+1)) :=
    C.fill a.val a.property.1 (Finset.card_pos.mp (by rw [a.property.2]; omega)) _
      (homResidual f g n h (basis a)) (residual_support C f g hf hg n h hh a 1) (hc a)
  let J (a : K.Face (n+1)) := (H' a).choose
  refine ⟨extend J,?_,?_⟩
  · intro a c
    rw [extend_single]
    intro b hb
    exact (H' a).choose_spec.1 b (fun he => hb (by simp only [Finsupp.smul_apply,J,smul_eq_mul,he,mul_zero]))
  · intro x
    have he : (d L (n+1)).comp (extend J) = homResidual f g n h := by
      apply Finsupp.addHom_ext
      intro a c
      have Hc : ∀ t : Bit, t=0 ∨ t=1 := by decide
      obtain (hc | hc) := Hc c
      · simp [hc]
      · simp only [hc,AddMonoidHom.comp_apply,extend_single,one_smul]
        exact (H' a).choose_spec.2
    exact DFunLike.congr_fun he x

private theorem carrier_controlled (C : Carrier K L) (f g : ChainMap K L)
    (hf : Carried C f) (hg : Carried C g) (h0 : f.app 0 = g.app 0) (n : Nat) :
    ∃ (h : Chain K n →+ Chain L (n+1)) (j : Chain K (n+1) →+ Chain L (n+2)),
      Controls C n h ∧ Controls C (n+1) j ∧
      ∀ x, d L (n+1) (j x) = homResidual f g n h x := by
  induction n with
  | zero =>
    have hz : Controls C 0 (0 : Chain K 0 →+ Chain L 1) := fun _ _ => supported_zero _
    obtain ⟨j,hj,hj'⟩ := next_control C f g hf hg 0 0 hz (fun a => residual_cycle_zero f g h0 (basis a))
    exact ⟨0,j,hz,hj,hj'⟩
  | succ n ih =>
    obtain ⟨h,j,_,hj,hj'⟩ := ih
    obtain ⟨k,hk,hk'⟩ := next_control C f g hf hg (n+1) j hj
      (fun a => residual_cycle_succ f g n h j hj' (basis a))
    exact ⟨j,k,hj,hk,hk'⟩

/-- The reduced mod-two acyclic carrier lemma for carriers that are single simplices. -/
theorem carrier_homologous (C : Carrier K L) (f g : ChainMap K L)
    (hf : Carried C f) (hg : Carried C g) (h0 : f.app 0 = g.app 0)
    (x : Chain K n) (hx : Cycle x) :
    ∃ y : Chain L (n+1), d L n y = f.app n x + g.app n x := by
  cases n with
  | zero => exact ⟨0,by simp [h0,add_self_chain]⟩
  | succ n =>
    obtain ⟨h,j,_,_,hj⟩ := carrier_controlled C f g hf hg h0 n
    refine ⟨j x,?_⟩
    change d K n x = 0 at hx
    rw [hj,homResidual_apply,hx,map_zero,add_zero]

def Contiguous (f g : Map K L) : Prop :=
  ∀ s, K.face s → L.face (s.image f.toFun ∪ s.image g.toFun)

theorem push_agree_empty (f g : Map K L) : push f 0 = push g 0 := by
  classical
  apply Finsupp.addHom_ext
  intro a c
  ext b
  have ha := Finset.card_eq_zero.mp a.property.2
  simp [push_single,ha]

/-- Contiguous vertex maps send every reduced cycle to homologous cycles. -/
theorem contiguous_homologous (f g : Map K L) (h : Contiguous f g)
    (x : Chain K n) (hx : Cycle x) :
    ∃ y : Chain L (n+1), d L n y = push f n x + push g n x := by
  let C : Carrier K L :=
    ⟨fun s => s.image f.toFun ∪ s.image g.toFun,
      fun _ sub => Finset.union_subset_union (Finset.image_subset_image sub) (Finset.image_subset_image sub),
      by
        intro s hs H n x hx hc
        obtain ⟨v,hv⟩ := (H.image f.toFun).mono Finset.subset_union_left
        exact fill_supported _ (h s hs) v hv x hx hc⟩
  exact carrier_homologous C (simplicialChainMap f) (simplicialChainMap g)
    (push_carried C f (fun _ _ => Finset.subset_union_left))
    (push_carried C g (fun _ _ => Finset.subset_union_right))
    (push_agree_empty f g) x hx

#print axioms carrier_homologous
#print axioms contiguous_homologous

end
end Zaremsky.Simplicial.FiniteSupport
