import ZaremskyTwoFlatObstruction
import ZaremskyQuadraticMaskSpectrum

namespace Zaremsky.AffineFibers
open Zaremsky.AffineBaseline Zaremsky.Fourier Zaremsky.DiagonalFour
open Zaremsky.TailContainer Zaremsky.TwoFlatObstruction

variable {U : Type*} [AddCommGroup U]
noncomputable section
local instance (M : V →+ U) : Fintype M.ker := Fintype.ofFinite _

def fiber (M : V →+ U) (b : V) : IndexedFlat M.ker :=
  ⟨encode b,fun x => encode x.val,encode_zero,
    fun x y => encode_add x.val y.val,
    fun _ _ h => Subtype.ext (encode_inj h)⟩

theorem mem_fiber (M : V →+ U) (b x : V) :
    encode x ∈ points (fiber M b) ↔ M x = M b := by
  classical
  have he (p : M.ker) : point (fiber M b) p = encode (b+p.val) :=
    Subtype.ext (encode_add b p.val).symm
  constructor
  · intro h
    obtain ⟨p,_,hp⟩ := Finset.mem_map.mp h
    change point (fiber M b) p = encode x at hp
    rw [he] at hp
    have hh := encode_inj hp
    have hzero : M p.val = 0 := p.property
    rw [← hh,map_add,hzero,add_zero]
  · intro hx
    have hzero : M (x-b) = 0 := by rw [map_sub,hx,sub_self]
    apply Finset.mem_map.mpr
    refine ⟨⟨x-b,hzero⟩,Finset.mem_univ _,?_⟩
    change point (fiber M b) ⟨x-b,hzero⟩ = encode x
    rw [he]
    congr 1
    rw [add_comm,sub_add_cancel]

theorem card_fiber (M : V →+ U) (b : V) :
    (points (fiber M b)).card = Nat.card M.ker := by
  simp only [points,Finset.card_map,Finset.card_univ,Nat.card_eq_fintype_card]

theorem ambient_card : Nat.card V = 16384 := by
  rw [Nat.card_eq_fintype_card,Fintype.card_pi_const,ZMod.card]
  decide

theorem card_ker (M : V →+ U) (hM : Function.Surjective M) :
    Nat.card M.ker * Nat.card U = 16384 := by
  have h := M.ker.card_mul_index
  rw [AddSubgroup.index_ker M,AddMonoidHom.range_eq_top.mpr hM,AddSubgroup.card_top,ambient_card] at h
  exact h

variable {U' : Type*} [AddCommGroup U']


theorem fiber_inter (M : V →+ (U × U')) (b : V) :
    points (fiber ((AddMonoidHom.fst U U').comp M) b) ∩
      points (fiber ((AddMonoidHom.snd U U').comp M) b) = points (fiber M b) := by
  ext a
  obtain ⟨x,rfl⟩ := QuadraticMaskSpectrum.encode_surj a
  rw [Finset.mem_inter,mem_fiber,mem_fiber,mem_fiber]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

#print axioms fiber_inter
end
end Zaremsky.AffineFibers
