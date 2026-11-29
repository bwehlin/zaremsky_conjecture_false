import ZaremskyTopDerivatives

namespace Zaremsky.CubicLeading
open Zaremsky.AffineBaseline Zaremsky.CubicSlices Zaremsky.TopDerivatives

variable {W : Type*} [AddCommGroup W]

/-- In characteristic two the determinant terms have the same sign. -/
def leading (f : W → Bit) (x y z : W) : Bit := iter [x,y,z] f 0

def volume (a b c : W →+ Bit) (x y z : W) : Bit :=
  a x*b y*c z + a x*b z*c y + a y*b x*c z +
    a y*b z*c x + a z*b x*c y + a z*b y*c x

theorem leading_add (f g : W → Bit) (x y z : W) :
    leading (fun u => f u+g u) x y z = leading f x y z + leading g x y z := by
  simp only [leading,iter,d,zero_add]
  ring

private theorem h2 : (2:Bit)=0 := by decide
private theorem h4 : (4:Bit)=0 := by decide
private theorem h6 : (6:Bit)=0 := by decide
private theorem h8 : (8:Bit)=0 := by decide

/-- Third differences of a triple affine product discard the shifts. -/
theorem leading_product (a b c : W →+ Bit) (A B C : Bit) (x y z : W) :
    leading (fun u => (A+a u)*(B+b u)*(C+c u)) x y z = volume a b c x y z := by
  simp only [leading,iter,d,volume,map_add,map_zero,zero_add,add_zero]
  ring_nf
  simp only [h2,h4,h6,h8,mul_zero,zero_mul,zero_add,add_zero]

private theorem qadd (q : W → Bit) (P : W →+ (W →+ Bit))
    (hP : ∀ x y, P y x = q (x+y)+q x+q y+q 0) (x y : W) :
    q (x+y) = P y x+q x+q y+q 0 := by
  rw [hP]
  ring_nf
  simp only [h2,mul_zero,zero_add,add_zero]

/-- The third difference of an affine factor times a quadratic. -/
theorem leading_linear_quadratic (q : W → Bit) (P : W →+ (W →+ Bit))
    (hP : ∀ x y, P y x = q (x+y)+q x+q y+q 0)
    (a : W →+ Bit) (A : Bit) (x y z : W) :
    leading (fun u => (A+a u)*q u) x y z =
      a x*P z y+a y*P z x+a z*P y x := by
  simp only [leading,iter,d,zero_add,map_add,map_zero,add_zero]
  simp only [qadd q P hP, map_add]
  ring_nf
  simp only [h2,h4,h6,h8,mul_zero,zero_mul,zero_add,add_zero]

/-- The radical of an independent triple product is the common kernel. -/
theorem volume_radical (a b c : W →+ Bit)
    (hs : Function.Surjective (fun u => (a u,b u,c u))) (x : W) :
    (∀ y z, volume a b c x y z = 0) ↔ a x=0 ∧ b x=0 ∧ c x=0 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := hs (1,0,0)
    obtain ⟨v,hv⟩ := hs (0,1,0)
    obtain ⟨w,hw⟩ := hs (0,0,1)
    have hua : a u=1 := congrArg Prod.fst hu
    have hub : b u=0 := congrArg (fun x : Bit×Bit×Bit => x.2.1) hu
    have huc : c u=0 := congrArg (fun x : Bit×Bit×Bit => x.2.2) hu
    have hva : a v=0 := congrArg Prod.fst hv
    have hvb : b v=1 := congrArg (fun x : Bit×Bit×Bit => x.2.1) hv
    have hvc : c v=0 := congrArg (fun x : Bit×Bit×Bit => x.2.2) hv
    have hwa : a w=0 := congrArg Prod.fst hw
    have hwb : b w=0 := congrArg (fun x : Bit×Bit×Bit => x.2.1) hw
    have hwc : c w=1 := congrArg (fun x : Bit×Bit×Bit => x.2.2) hw
    refine ⟨?_,?_,?_⟩
    · simpa only [volume,hva,hvb,hvc,hwa,hwb,hwc,zero_mul,mul_zero,one_mul,mul_one,
        add_zero,zero_add] using h v w
    · simpa only [volume,hua,hub,huc,hwa,hwb,hwc,zero_mul,mul_zero,one_mul,mul_one,
        add_zero,zero_add] using h u w
    · simpa only [volume,hua,hub,huc,hva,hvb,hvc,zero_mul,mul_zero,one_mul,mul_one,
        add_zero,zero_add] using h u v
  · rintro ⟨ha,hb,hc⟩ y z
    simp [volume,ha,hb,hc]

#print axioms leading_product
#print axioms leading_linear_quadratic
#print axioms volume_radical
end Zaremsky.CubicLeading
