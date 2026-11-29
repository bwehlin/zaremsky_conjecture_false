import ZaremskyQuarticCaseExclude
import ZaremskyCarrierRemainder

namespace Zaremsky.QuarticCarrier
open scoped BigOperators
open Zaremsky.Fourier Zaremsky.DiagonalFour Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.CubicSlices Zaremsky.QuadraticWeight

/-- The quartic mask restricted to an affine codimension-two quadratic carrier. -/
structure Carrier (F : Word → Int) where
  H : Type
  [groupH : AddCommGroup H]
  [finiteH : Fintype H]
  incl : H →+ V
  inj : Function.Injective incl
  b : V
  q : H → Bit
  hcard : Fintype.card H = 4096
  hquad : QuadraticPolar.hasPolar q
  hmask : ∀ x : H, ((walsh F (encode (b+incl x)).val / 32 : Int) : Bit) = q x
  hweight : weight q < 2048
  hnzero : ∃ x : H, q x = 1

attribute [instance] Carrier.groupH Carrier.finiteH

end Zaremsky.QuarticCarrier
