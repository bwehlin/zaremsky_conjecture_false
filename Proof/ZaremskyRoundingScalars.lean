import ZaremskyExcludeNine

namespace Zaremsky.RoundingScalars

def budget (n : Nat) : Int := (n%2 : Nat)+8*(n/2 : Nat)
def near (n : Nat) : Int := ((n+4)/8 : Nat)
def residue (n : Nat) (q : Int) : Int := (n:Int)-8*q
def r (n : Nat) := residue n (near n)
def alt (n : Nat) := if r n≤0 then near n-1 else near n+1

theorem remainder_bounds (n : Nat) : -4≤r n ∧ r n≤3 := by
  unfold r residue near
  omega

theorem alt_odd (n : Nat) : (alt n-near n)%2=1 := by unfold alt; split <;> omega

theorem alt_bounds (n : Nat) : -8≤residue n (alt n) ∧ residue n (alt n)≤8 := by
  have h := remainder_bounds n
  unfold alt
  split <;> unfold r residue at * <;> omega

theorem near_dom (n : Nat) : |r n|≤n := by
  have h := remainder_bounds n
  by_cases hn : 4≤n
  · rw [abs_le]; omega
  · have he : near n=0 := by unfold near; omega
    simp [r,residue,he]

theorem near_budget (n : Nat) : (r n)^2≤budget n := by
  have h := remainder_bounds n
  by_cases hn : 4≤n
  · have hN : 16≤budget n := by unfold budget; omega
    have h₁ := mul_nonneg (show 0≤r n+4 by omega) (show 0≤4-r n by omega)
    nlinarith
  · have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases e with rfl|rfl|rfl|rfl <;> decide

theorem alt_large (n : Nat) (hn : 10≤n) :
    (residue n (alt n))^2≤budget n ∧ |residue n (alt n)|≤n := by
  have h := alt_bounds n
  refine ⟨?_,by rw [abs_le]; omega⟩
  by_cases h16 : 16≤n
  · have hN : 64≤budget n := by unfold budget; omega
    have h₁ := mul_nonneg (show 0≤residue n (alt n)+8 by omega)
      (show 0≤8-residue n (alt n) by omega)
    nlinarith
  · have e : n=10 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 ∨ n=15 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem alt_mid (n : Nat) (hn : 5≤n) (hm : n≤9) :
    (residue n (alt n))^2-r n^2≤2*(budget n-r n^2) ∧
    |residue n (alt n)|≤n := by
  have e : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> decide

theorem near_slack_large (n : Nat) (hn : 6≤n) (hm : n≤9) :
    20≤budget n-r n^2 ∧ |r n|≤(n:Int)-2 := by
  have e : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> decide

theorem even_large (n : Nat) (hn : 6≤n) (hm : n≤9) :
    let q : Int := if n=9 then 2 else 0
    q%2=0 ∧ (residue n q)^2≤64 ∧ |residue n q|≤n := by
  have e : n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> decide

theorem small_budget (n : Nat) (hn : n≤3) : (n:Int)^2≤budget n := by
  have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases e with rfl|rfl|rfl|rfl <;> decide

theorem small_square (n : Nat) (hn : n≤2) : (n:Int)^2=(n%2 : Nat)+4*(n/2 : Nat) := by
  have e : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases e with rfl|rfl|rfl <;> decide

#print axioms alt_mid
end Zaremsky.RoundingScalars
