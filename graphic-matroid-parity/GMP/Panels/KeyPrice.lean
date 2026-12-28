import GMP.Panels.KeySolve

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

namespace Bag

variable {h} (B : h.Bag)


open Matrix

theorem charge_K (run : Change.Lineage G.matrix s t h.code) (reg : B.K.det ≠ 0)
    (l : B.Unused c₁) (r : B.Unused c₂) (sol : B.Solves c₂ C) :
    ∑ x, C x * B.load c₁ x =
      ∑ i, ∑ j, B.vector c₁ i * B.K⁻¹ i j * B.vector c₂ j := by
  have eq := congrArg (B.K⁻¹ *ᵥ ·) (B.solve_K run r sol)
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr reg),one_mulVec] at eq
  rw [B.sum_load run sol.here (B.killed sol) l]
  apply sum_congr rfl
  intro i _
  rw [show C i.val = _ from congrFun eq i,mul_comm,Matrix.mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_assoc]


end Bag
end GMP.Panels.FrozenChart

