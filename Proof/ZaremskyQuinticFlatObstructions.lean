import ZaremskyQuinticCoordinates
import ZaremskyQuarticClassification

namespace Zaremsky.QuinticFlatObstructions
open Zaremsky.Fourier Zaremsky.AffineBaseline Zaremsky.TailContainer
open Zaremsky.AffineFibers Zaremsky.TwoFlatObstruction

noncomputable section
local instance {U : Type} [AddCommGroup U] (M : V →+ U) : Fintype M.ker := Fintype.ofFinite _

def oddMask (F : Word → Int) (v : V) : Bit :=
  ((walsh F (encode v).val/64 : Int):Bit)

theorem mask_positive (F : Word→Int)
    (hp : ∀ a∈labels,0≤walsh F a) (v : V) (hv : oddMask F v=1) :
    64≤walsh F (encode v).val := by
  have h := (ZMod.intCast_eq_intCast_iff' _ 1 2).mp hv
  have h' := hp _ (encode v).property
  omega

/-- No original candidate's step-64 mask contains a full affine
nine-flat. Its spectral density would dominate a mass-two flat. -/
theorem flat_impossible {U : Type} [AddCommGroup U]
    (F : Word→Int) (M : V →+ U) (b : V) (hc : Nat.card M.ker=512)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels, 0≤walsh F a)
    (hpar : ∀ a∈labels, F a%2=w a%2)
    (hcap : ∀ a∈labels,-max (w a) (-w a)≤F a ∧ F a≤max (w a) (-w a))
    (h : ∀ v, M v=M b → oddMask F v=1) : False := by
  classical
  have hdom : ∀ a∈labels, walsh (physical (fiber M b)) a≤walsh F a := by
    intro a ha
    obtain ⟨v,he⟩ := QuadraticMaskSpectrum.encode_surj ⟨a,ha⟩
    have he' : (encode v).val=a := congrArg Subtype.val he
    rw [← he']
    rw [raw_indicator _ 64 (by rw [← Nat.card_eq_fintype_card,hc]; decide)]
    by_cases hh : M v=M b
    · rw [ite_eq_left ((mem_fiber M b v).mpr hh)]
      exact mask_positive F hpos v (h v hh)
    · rw [ite_eq_right (fun he => hh ((mem_fiber M b v).mp he))]
      exact hpos _ (encode v).property
  have hh := RecoveryCandidate.dominated_flat_small (fiber M b) F h0 hpar hcap hdom
  rw [←Nat.card_eq_fintype_card,hc] at hh
  omega

/-- Nor can the mask contain a symmetric difference of two affine
nine-flats intersecting in at most 64 points. -/
theorem two_flat_impossible {U U' : Type} [AddCommGroup U] [AddCommGroup U']
    (F : Word→Int) (M : V →+ U) (N : V →+ U') (b c : V)
    (hM : Nat.card M.ker=512) (hN : Nat.card N.ker=512)
    (hI : (points (fiber M b) ∩ points (fiber N c)).card≤64)
    (h0 : F FlatRemoval.origin=6) (hpos : ∀ a∈labels, 0≤walsh F a)
    (hpar : ∀ a∈labels, F a%2=w a%2)
    (h : ∀ v, (M v=M b ↔ N v≠N c) → oddMask F v=1) : False := by
  apply TwoFlatObstruction.impossible F (fiber M b) (fiber N c) 64 (by decide)
    (by rw [←Nat.card_eq_fintype_card,hM]; decide)
    (by rw [←Nat.card_eq_fintype_card,hN]; decide)
    (by omega) h0 hpos hpar
  intro a ha
  obtain ⟨v,rfl⟩ := QuadraticMaskSpectrum.encode_surj a
  rw [mem_fiber,mem_fiber] at ha
  exact mask_positive F hpos v (h v ha)

theorem upper_inter {U U' : Type} [AddCommGroup U] [AddCommGroup U']
    (M : V →+ U) (N : V →+ U') (b c : V) (h : Nat.card (M.prod N).ker≤64) :
    (points (fiber M b) ∩ points (fiber N c)).card≤64 := by
  classical
  let S := points (fiber M b) ∩ points (fiber N c)
  by_cases he : S.Nonempty
  · obtain ⟨l,hl⟩ := he
    obtain ⟨v,rfl⟩ := QuadraticMaskSpectrum.encode_surj l
    have hv₁ : M v=M b := (mem_fiber M b v).mp (Finset.mem_inter.mp hl).1
    have hv₂ : N v=N c := (mem_fiber N c v).mp (Finset.mem_inter.mp hl).2
    have hEq : S=points (fiber (M.prod N) v) := by
      ext a
      obtain ⟨x,rfl⟩ := QuadraticMaskSpectrum.encode_surj a
      dsimp only [S]
      rw [Finset.mem_inter,mem_fiber,mem_fiber,mem_fiber,←hv₁,←hv₂]
      exact ⟨fun he => Prod.ext he.1 he.2,fun he => ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩⟩
    change S.card≤64
    rwa [hEq,card_fiber]
  · have hz := Finset.not_nonempty_iff_eq_empty.mp he
    change S.card≤64
    simp [hz]

#print axioms flat_impossible
#print axioms two_flat_impossible
end
end Zaremsky.QuinticFlatObstructions
