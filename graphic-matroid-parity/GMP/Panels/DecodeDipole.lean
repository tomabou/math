import GMP.Panels.DecodeAux
import GMP.Panels.DecodeDual

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

open Harmonic Matrix

variable {b₀ c₀ : Bit}


theorem hollow_regular : h.hollow.det ≠ 0 := by
  intro singular
  obtain ⟨L,nz,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  let E := h.injectAt (fun e => e.val.2) L
  have aux {x} (ne : E x ≠ 0) : OnDummy t x := by
    obtain ⟨e,rfl⟩ := h.inject_hit ne
    exact ⟨_,e.property,.inr rfl⟩
  have live : h.Carrier E := fun _ p => .inr (aux p)
  have kill : h.Killed E := by
    intro e me
    rw [show E = _ from (rfl : E = h.injectAt (fun e => e.val.2) L),h.inject_face]
    exact congrFun eq ⟨e,me⟩
  have zero : h.majorPart E = 0 := by
    funext x
    rw [majorPart]
    split
    · next valid =>
      by_contra ne
      exact h.major_dummy (aux ne) valid
    rfl
  apply nz
  funext e
  rw [← h.inject_bud L e]
  exact h.quiet_bud live kill zero e.property

theorem dipole (i : ℕ) (c : Bit) : ∃ C, h.Dipole i C c := by
  let v := fun e : h.Fork => c * atom (h.bud i) e.val.2
  let L := h.hollowᵀ⁻¹ *ᵥ v
  have eq : h.hollowᵀ *ᵥ L = v := by
    have unit : IsUnit h.hollowᵀ.det := by
      rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr h.hollow_regular
    exact (Matrix.mulVec_mulVec v _ _).trans (by rw [Matrix.mul_nonsing_inv _ unit,one_mulVec])
  refine ⟨h.injectAt (fun e => e.val.1) L,?_,?_⟩
  · intro x nz
    obtain ⟨e,rfl⟩ := h.inject_hit nz
    exact ⟨_,e.property,rfl⟩
  intro e me
  rw [h.inject_face]
  refine Eq.trans ?_ (congrFun eq ⟨e,me⟩)
  apply sum_congr rfl
  intro f _
  exact congrArg (· * L f) (Pf.bit_symmetric t e.2 f.val.1)

end GMP.Panels.FrozenChart

