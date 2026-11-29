import ZaremskyProfileCheck
import ZaremskyProfileContradictionCore

namespace Zaremsky.ProfileContradiction
open Zaremsky.AffineBaseline Zaremsky.CubicNormalForm Zaremsky.RecoveryCandidate
open Zaremsky.FlatProfile Zaremsky.FlatExtras Zaremsky.TernaryModel
open Zaremsky.TernaryRankBridge Zaremsky.ProfileSound Zaremsky.ProfileBlocks
open scoped BigOperators
variable {G R : Type*} [AddCommGroup G] [Module Bit G] [Fintype G] [DecidableEq G] [Fintype R]

/-- The residual ternary sign-moment model of a rank-four flat is impossible. -/
theorem no_model (M : Model G R) : False := by
  apply no_model_of_verified M
  intro mode x y h
  cases mode with
  | pair=>exact checked_pair x y h
  | line=>exact checked_line x y h
  | cube=>exact checked_cube x y h

#print axioms no_model
end Zaremsky.ProfileContradiction
