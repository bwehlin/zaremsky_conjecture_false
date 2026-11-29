import ZaremskyTailScalar

namespace Zaremsky.StrongTailScalars
open scoped BigOperators
variable {I : Type*} [DecidableEq I]

/-- The cap-enhanced square lower bound extends the affine-tail test
from density 1/64 to density 1/32. -/
theorem impossible (all top out : Finset I) (R z : I → ℚ) (a t : ℚ)
    (ha : 0≤a ∧ a≤1/32) (ht : 0≤t ∧ t≤1/6)
    (hTop : top⊆all) (hOut : out⊆all\top) (hc : top.card=11)
    (hR : ∀ i∈all, 0≤R i ∧ R i≤a ∧ R i^2=a*R i)
    (hz : ∀ i∈all,0≤z i)
    (hLo : ∀ i∈top, t≤z i) (hHi : ∀ i∈all\top, z i≤t)
    (hMass : (∑ i∈all,(R i+z i))=6) (hM : (∑ i∈all,z i)≤2)
    (hStrong : (25:ℚ)/32 < ∑ i∈all,(R i+z i)^2)
    (hTail : (15:ℚ)/64 ≤ ∑ i∈out,(R i+z i)^2) : False := by
  let M := ∑ i∈all,z i
  let b := ∑ i∈top,(z i-t)
  have hM0 : 0≤M := Finset.sum_nonneg hz
  have hb : 0≤b := Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (hLo i hi))
  have hb' : (∑ i∈top,z i) = 11*t+b := by
    unfold b
    simp only [Finset.sum_sub_distrib,Finset.sum_const,hc,nsmul_eq_mul]
    push_cast
    ring
  have hRest : ∑ i∈all\top,z i = M-11*t-b := by
    have hh := Finset.sum_sdiff (f:=z) hTop
    rw [hb'] at hh
    change _ + _=M at hh
    linarith
  have hRest0 : 0≤M-11*t-b := by
    rw [← hRest]
    exact Finset.sum_nonneg (fun i hi => hz i (Finset.mem_sdiff.mp hi).1)
  have hz2Top : ∑ i∈top,z i^2 ≤ 11*t^2+2*t*b+b^2 := by
    have hs : (∑ i∈top,(z i-t)^2) ≤ b^2 := by
      have hh (i : I) (hi : i∈top) : (z i-t)^2≤b*(z i-t) := by
        have hh := Finset.single_le_sum (s:=top) (f:=fun i => z i-t)
          (fun j hj => sub_nonneg.mpr (hLo j hj)) hi
        change z i-t≤b at hh
        have h := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (hLo i hi))
        simpa only [pow_two] using h
      have hh := Finset.sum_le_sum hh
      rw [← Finset.mul_sum] at hh
      change _≤b*b at hh
      simpa only [pow_two] using hh
    have hpoint (i : I) : z i^2=t^2+2*t*(z i-t)+(z i-t)^2 := by ring
    simp only [hpoint,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,hc,nsmul_eq_mul]
    change 11*t^2+2*t*b+(∑ i∈top,(z i-t)^2) ≤ _
    linarith only [hs]
  have hz2Rest : (∑ i ∈ all\top,z i^2) ≤ t*(M-11*t-b) := by
    have hh (i : I) (hi : i∈all\top) : z i^2≤t*z i :=
      by simpa only [pow_two] using mul_le_mul_of_nonneg_right (hHi i hi) (hz i (Finset.mem_sdiff.mp hi).1)
    have h := Finset.sum_le_sum hh
    rw [← Finset.mul_sum,hRest] at h
    exact h
  have hZ : (∑ i ∈ all,z i^2) ≤ t*M+t*b+b^2 := by
    have he := Finset.sum_sdiff (f:=fun i => z i^2) hTop
    nlinarith only [he,hz2Top,hz2Rest]
  have hSumR : (∑ i∈all,R i)=6-M := by
    rw [Finset.sum_add_distrib] at hMass
    change _+M=6 at hMass
    linarith
  have hzBig : (17:ℚ)/32 < ∑ i∈all,z i^2 := by
    have hpoint (i : I) (hi : i∈all) : (R i+z i)^2≤z i^2+a*R i+2*a*z i := by
      have h := mul_le_mul_of_nonneg_right (hR i hi).2.1 (hz i hi)
      nlinarith only [h,(hR i hi).2.2]
    have h := Finset.sum_le_sum hpoint
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,hSumR] at h
    change _ ≤ (∑ i∈all,z i^2)+a*(6-M)+2*a*M at h
    have hh := mul_le_mul ha.2 (show 6+M≤8 by linarith only [show M≤2 from hM]) (by linarith) (by norm_num)
    nlinarith only [hStrong,h,hh]
  have hRout : ∑ i∈out,R i ≤ 6-M := by
    rw [← hSumR]
    exact Finset.sum_le_sum_of_subset_of_nonneg (hOut.trans Finset.sdiff_subset)
      (fun i hi _ => (hR i hi).1)
  have hZout : ∑ i∈out,z i ≤ M-11*t-b := by
    rw [← hRest]
    exact Finset.sum_le_sum_of_subset_of_nonneg hOut (fun i hi _ => hz i (Finset.mem_sdiff.mp hi).1)
  have hUp : (∑ i∈out,(R i+z i)^2) ≤ 1/8+(t+1/16)*(2-11*t-b) := by
    have hpoint (i : I) (hi : i∈out) :
        (R i+z i)^2≤a*R i+(t+2*a)*z i := by
      have hx := (Finset.mem_sdiff.mp (hOut hi)).1
      have h := mul_le_mul_of_nonneg_right (hR i hx).2.1 (hz i hx)
      have hh := mul_le_mul_of_nonneg_right (hHi i (hOut hi)) (hz i hx)
      nlinarith only [h,hh,(hR i hx).2.2]
    have h := Finset.sum_le_sum hpoint
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at h
    have hp := mul_le_mul_of_nonneg_left hRout ha.1
    have hq := mul_le_mul_of_nonneg_left hZout (show 0≤t+2*a by linarith [ht.1,ha.1])
    have hD := mul_nonneg (show 0≤2-M from sub_nonneg.mpr hM) (show 0≤t+a by linarith [ht.1,ha.1])
    have hA := mul_nonneg (show 0≤1/32-a from sub_nonneg.mpr ha.2)
      (show 0≤8-22*t-2*b by linarith [hRest0])
    nlinarith only [h,hp,hq,hD,hA]
  have hZ' : (17:ℚ)/32 < t*2+t*b+b^2 := by
    have hp := mul_le_mul_of_nonneg_left hM ht.1
    linarith only [hZ,hzBig,hp]
  by_cases hsmall : t≤1/10
  · have hb' : (1:ℚ)/2 < b := by
      apply lt_of_not_ge
      intro h
      have htB := mul_le_mul hsmall h hb (by norm_num : (0:ℚ)≤1/10)
      have hB := mul_le_mul h h hb (by norm_num : (0:ℚ)≤1/2)
      nlinarith only [hZ',hsmall,htB,hB]
    have hK := mul_nonneg (show 0≤t+1/16 by linarith [ht.1])
      (show 0≤b-1/2 by linarith)
    nlinarith only [hTail,hUp,hK,sq_nonneg (22*t-13/16)]
  · have hb' : (7:ℚ)/20 < b := by
      apply lt_of_not_ge
      intro h
      have htB := mul_le_mul ht.2 h hb (by norm_num : (0:ℚ)≤1/6)
      have hB := mul_le_mul h h hb (by norm_num : (0:ℚ)≤7/20)
      nlinarith only [hZ',ht.2,htB,hB]
    have hK := mul_nonneg (show 0≤t+1/16 by linarith [ht.1])
      (show 0≤b-7/20 by linarith)
    have hD := mul_nonneg (show 0≤t-1/10 by linarith)
      (show 0≤11*(t+1/10)-77/80 by linarith)
    nlinarith only [hTail,hUp,hK,hD]

#print axioms impossible
end Zaremsky.StrongTailScalars
