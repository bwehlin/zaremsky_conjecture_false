import ZaremskyEighthEqualPairs

namespace Zaremsky.EighthGoodPair
open scoped BigOperators

variable {A I : Type*} [Fintype A] [Fintype I]

structure Law (A I : Type*) [Fintype A] [Fintype I] where
  n : A→Nat
  y : A→I→Int
  sign : ∀ a i, y a i=1 ∨ y a i= -1
  mass : (∑ a,(n a:Int))=48
  inj : Function.Injective y
  s : Int
  prod : ∀ a,(∏ i,y a i)=s
  first : ∀ i,(∑ a,(n a:Int)*y a i)=8
  third : ∀ i j k,i≠j → i≠k → j≠k →
    (∑ a,(n a:Int)*(y a i*y a j*y a k))=0

def Law.good (M : Law A I) (i j : I) : Prop :=
  i≠j ∧ (∑ a,(M.n a:Int)*(M.y a i*M.y a j))=40

def Law.singleton (M : Law A I) (a : A) (i : I) : Prop :=
  M.y a i= -1 ∧ ∀ j≠i,M.y a j=1

def Law.sep (M : Law A I) (i j : I) : Finset A :=
  Finset.univ.filter (fun a=>M.y a i≠M.y a j)

theorem Law.sep_weight (M : Law A I) (i j : I) :
    2*(∑ a∈M.sep i j,(M.n a:Int))=
      (∑ a,(M.n a:Int))-(∑ a,(M.n a:Int)*(M.y a i*M.y a j)) := by
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,Law.sep,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rcases M.sign a i with h|h <;> rcases M.sign a j with h'|h' <;> simp [h,h'] <;> ring

theorem Law.sep_moment (M : Law A I) (i j k : I) :
    2*(∑ a∈M.sep i j,(M.n a:Int)*M.y a k)=
      (∑ a,(M.n a:Int)*M.y a k)-(∑ a,(M.n a:Int)*(M.y a i*M.y a j*M.y a k)) := by
  rw [←Finset.sum_sub_distrib,Finset.mul_sum,Law.sep,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rcases M.sign a i with h|h <;> rcases M.sign a j with h'|h' <;> simp [h,h'] <;> ring

theorem Law.good_symm (M : Law A I) {i j : I} (h : M.good i j) : M.good j i :=
  ⟨h.1.symm,by simpa only [mul_comm (M.y _ j) (M.y _ i)] using h.2⟩

/-- A good pair of an eighth law forces two copies of each of its
singleton atoms. This deduction does not assume quarter integrality. -/
theorem Law.good_singleton (M : Law A I) {i j : I} (h : M.good i j) :
    ∃ a,M.singleton a i ∧ M.n a=2 := by
  classical
  have hC : (∑ a∈M.sep i j,(M.n a:Int))=4 := by
    have H := M.sep_weight i j
    rw [M.mass,h.2] at H
    omega
  have hXi : (∑ a∈M.sep i j,(M.n a:Int)*M.y a i)=0 := by
    have H := M.sep_moment i j i
    have hf (a : A) : M.y a i*M.y a j*M.y a i=M.y a j := by
      rcases M.sign a i with h|h <;> rw [h] <;> ring
    rw [show (∑ a,(M.n a:Int)*(M.y a i*M.y a j*M.y a i))=∑ a,(M.n a:Int)*M.y a j from
      Finset.sum_congr rfl (fun a _=>by rw [hf]),M.first i,M.first j] at H
    omega
  have hOut (a : A) (ha : a∈M.sep i j) (hn : 0<M.n a) (k : I) (hk : k≠i) (hk' : k≠j) :
      M.y a k=1 := by
    have H := M.sep_moment i j k
    rw [M.first k,M.third i j k h.1 hk.symm hk'.symm] at H
    have hNon (b : A) (_ : b∈M.sep i j) : 0≤(M.n b:Int)-(M.n b:Int)*M.y b k := by
      rcases M.sign b k with h|h <;> rw [h] <;> omega
    have hZero : (∑ b∈M.sep i j,((M.n b:Int)-(M.n b:Int)*M.y b k))=0 := by
      rw [Finset.sum_sub_distrib,hC]
      omega
    have hAt := Finset.single_le_sum hNon ha
    rw [hZero] at hAt
    have hn' : 0<(M.n a:Int) := by exact_mod_cast hn
    rcases M.sign a k with h|h
    · exact h
    · rw [h] at hAt
      omega
  let T := (M.sep i j).filter (fun a=>M.y a i= -1)
  have hT : (∑ a∈T,(M.n a:Int))=2 := by
    have hP (a : A) : (M.n a:Int)*M.y a i=
        (M.n a:Int)-2*(if M.y a i= -1 then (M.n a:Int) else 0) := by
      rcases M.sign a i with he|he
      · simp [he]
      · rw [he,ite_eq_left rfl]
        ring
    rw [Finset.sum_congr rfl (fun a _=>hP a),Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_filter,hC] at hXi
    exact (by change 4-2*(∑ a∈T,(M.n a:Int))=0 at hXi; omega)
  obtain ⟨a,ha,haN⟩ : ∃ a∈T,0<M.n a := by
    apply Classical.byContradiction
    intro hh
    have hzero (a : A) (ha : a∈T) : M.n a=0 := by
      by_cases h : 0<M.n a
      · exact (hh ⟨a,ha,h⟩).elim
      · omega
    have H : (∑ a∈T,(M.n a:Int))=0 := Finset.sum_eq_zero (fun a ha=>by rw [hzero a ha]; rfl)
    omega
  have hOne (b : A) (hb : b∈T) (hbN : 0<M.n b) : M.singleton b i := by
    obtain ⟨hsep,hi⟩ := Finset.mem_filter.mp hb
    have he := (Finset.mem_filter.mp hsep).2
    have hj : M.y b j=1 := by rcases M.sign b j with hj|hj <;> omega
    refine ⟨hi,fun k hk=>?_⟩
    by_cases h : k=j
    · rwa [h]
    · exact hOut b hsep hbN k hk h
  have haS := hOne a ha haN
  have hSame (b : A) (hb : b∈T) (hn : 0<M.n b) : b=a := by
    apply M.inj
    have hbS := hOne b hb hn
    funext k
    by_cases h : k=i
    · rw [h,hbS.1,haS.1]
    · rw [hbS.2 k h,haS.2 k h]
  have hAt : (∑ b∈T,(M.n b:Int))=(M.n a:Int) := by
    apply Finset.sum_eq_single_of_mem a ha
    intro b hb hne
    by_cases hn : 0<M.n b
    · exact (hne (hSame b hb hn)).elim
    · omega
  exact ⟨a,haS,by omega⟩

theorem Law.sign_of_singleton (M : Law A I) {a : A} {i : I} (h : M.singleton a i) :
    M.s= -1 := by
  classical
  rw [←M.prod a,←Finset.prod_erase_mul Finset.univ (M.y a) (Finset.mem_univ i),h.1]
  rw [Finset.prod_eq_one (fun k hk=>h.2 k (Finset.mem_erase.mp hk).1),one_mul]

#print axioms Law.good_singleton
end Zaremsky.EighthGoodPair
