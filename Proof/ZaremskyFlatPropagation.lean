import ZaremskyFlatTypeRange
import ZaremskyTernaryRankBridge

namespace Zaremsky.FlatPropagation
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.Contraction Zaremsky.TernaryRankBridge Zaremsky.FlatTypeCounts
open scoped BigOperators
variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

abbrev Killed (M : TernaryModel.Model G R) (l : fullKer M) (a : G) :=
  ∀ j, M.v j=a→l.val j=0

theorem type_sum_zero (M : TernaryModel.Model G R) (l : fullKer M) {a : G}
    (h : Killed M l a) : typeSum M.v M.t l.val a=0 := by
  apply Finset.sum_eq_zero
  intro k _
  by_cases e : M.v k=a
  · simp [e,h _ e]
  · simp [e]

theorem missing_edge (M : TernaryModel.Model G R) (l : fullKer M)
    {i j : Index} (he : M.v i+M.v j∈missed M.v) :
    l.val i+l.val j=0 := by
  have ⟨hn,ha⟩ := (missed_mem _ _).mp he
  exact missing_sum M.v M.t l.val (kernel_eqs M l) i j
    (fun h=>hn (by rw [h,binary_add_self])) ha

theorem spread (M : TernaryModel.Model G R) (l : fullKer M)
    {a b : G} (he : a+b∈missed M.v)
    (ha : ∃ i, M.v i=a) (hb : Killed M l a) : Killed M l b := by
  obtain ⟨i,hi⟩ := ha
  intro j hj
  have h := missing_edge M l (i:=i) (j:=j) (by rwa [hi,hj])
  rwa [hb i hi,zero_add] at h

theorem spread_from (M : TernaryModel.Model G R) (l : fullKer M)
    {i : Index} {b : G} (he : M.v i+b∈missed M.v)
    (h : l.val i=0) : Killed M l b := by
  intro j hj
  have h' := missing_edge M l (i:=i) (j:=j) (by rwa [hj])
  rwa [h,zero_add] at h'

theorem killed_triangle (M : TernaryModel.Model G R) (l : fullKer M)
    {a b c : G} (hab : a+b∈missed M.v) (hac : a+c∈missed M.v)
    (hbc : b+c∈missed M.v) (hb : ∃ j,M.v j=b) (hc : ∃ j,M.v j=c) :
    Killed M l a := by
  obtain ⟨j,hj⟩ := hb
  obtain ⟨k,hk⟩ := hc
  intro i hi
  have H1 := missing_edge M l (i:=i) (j:=j) (by rwa [hi,hj])
  have H2 := missing_edge M l (i:=i) (j:=k) (by rwa [hi,hk])
  have H3 := missing_edge M l (i:=j) (j:=k) (by rwa [hj,hk])
  calc
    l.val i = 2*(l.val i+l.val j)+2*(l.val i+l.val k)-2*(l.val j+l.val k) := by
      have H : (4:T)=1 := by decide
      calc
        l.val i = 4*l.val i := by rw [H,one_mul]
        _ = _ := by ring
    _ = 0 := by rw [H1,H2,H3]; simp

theorem twins (M : TernaryModel.Model G R) (l : fullKer M)
    {a b : G} (hab : a+b∈missed M.v) (hb : ∃ j,M.v j=b)
    (h0 : Killed M l 0) (hdup : ∃ i j, i≠j ∧ M.v i=a ∧ M.v j=a) :
    Killed M l a := by
  obtain ⟨p,hp⟩ := hb
  obtain ⟨i,j,hne,hi,hj⟩ := hdup
  have h1 := missing_edge M l (i:=i) (j:=p) (by rwa [hi,hp])
  have h2 := missing_edge M l (i:=j) (j:=p) (by rwa [hj,hp])
  have h3 := kernel_eqs M l i j hne
  rw [hi,hj,binary_add_self,type_sum_zero M l h0,mul_zero,add_zero] at h3
  have hz : l.val p=0 := by
    calc
      l.val p = 2*(l.val i+l.val p)+2*(l.val j+l.val p)-2*(l.val i+l.val j) := by
        have H : (4:T)=1 := by decide
        calc
          l.val p = 4*l.val p := by rw [H,one_mul]
          _ = _ := by ring
      _ = 0 := by rw [h1,h2,h3]; simp
  exact spread_from M l (by rwa [hp,add_comm b a]) hz

theorem killed_with_target (M : TernaryModel.Model G R) (l : fullKer M)
    {i j : Index} (hij : i≠j) (h1 : l.val j=0)
    (h2 : Killed M l (M.v i+M.v j)) : l.val i=0 := by
  simpa [h1,type_sum_zero M l h2] using kernel_eqs M l i j hij

theorem singleton_target (M : TernaryModel.Model G R) (l : fullKer M)
    {i j k : Index} (hij : i≠j) (h1 : l.val i=0) (h2 : l.val j=0)
    (h : M.v i+M.v j=M.v k) (hk : ∀ k',M.v k'=M.v k→k'=k) : l.val k=0 := by
  have H := kernel_eqs M l i j hij
  rw [h1,h2,zero_add,zero_add,h,singleton_typeSum _ _ _ _ hk] at H
  have hn (x : Index) : M.t x≠0 := by
    intro hx
    have he := M.tsq x
    rw [hx,zero_mul] at he
    exact zero_ne_one he
  exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (hn i) (hn j)) |> fun he =>
    (mul_eq_zero.mp he).resolve_left (hn k)

theorem killed_zero_slot (M : TernaryModel.Model G R) (l : fullKer M)
    {i j : Index} (hi : M.v i≠0) (hj : M.v j≠0) (hm : M.v i+M.v j∈missed M.v)
    (hui : ∀ k,M.v k=M.v i→k=i) (huj : ∀ k,M.v k=M.v j→k=j) :
    Killed M l 0 := by
  intro z hz
  have ⟨hn,ha⟩ := (missed_mem _ _).mp hm
  exact zero_slot M.v M.t l.val (kernel_eqs M l) M.tsq z i j hz hi hj
    (fun h=>hn (by rw [h,binary_add_self])) ha hui huj

#print axioms killed_triangle
#print axioms twins
#print axioms singleton_target
end Zaremsky.FlatPropagation
