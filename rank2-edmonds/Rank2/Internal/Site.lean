import Rank2.Internal.Embed
import Rank2.Internal.Bridge

/-! The sole matrix inverse required by a single-coordinate update is
two by two. The formulas are valid including both directions of every
edge affected by the shift. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Site
open Pencil Transfer Bridge
open scoped Matrix

abbrev Square (K : Type) := Matrix (Fin 2) (Fin 2) K
variable {m : ℕ} {K : Type} [Field K] {r : Fin m} {x : K}
    {B S : Mid m K} {a : Left m K} {b : Right m K}

def probe (x : K) : Square K := x • (1 : Square K)
def little (A : Square K) (x : K) : Square K := res A (probe x)
def lift (r : Fin m) (W : Square K) := port r * W * (port r)ᵀ

theorem scale_eq (r : Fin m) (x : K) : scales (spike r x) = lift r (probe x) := by
  rw [spike_scales,lift,probe,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,pin]

theorem det_eq (B : Mid m K) (r : Fin m) (x : K) :
    (1-B*scales (spike r x)).det = (1-block B r r*probe x).det := by
  rw [scale_eq,lift,restrict_det,block_eq]

theorem regular_iff :
    regular B (scales (spike r x)) ↔ regular (block B r r) (probe x) := by
  rw [scale_eq,lift,restrict_regular,block_eq]

theorem solve_little (h : regular B (scales (spike r x))) :
    Resolves B (scales (spike r x)) (lift r (little (block B r r) x)) := by
  rw [scale_eq,lift,lift]
  have he := of_regular (regular_iff.mp h)
  rw [block_eq] at he
  rw [little,block_eq]
  exact restrict_res _ he

theorem solve_eq (h : Resolves B (scales (spike r x)) S) :
    S = lift r (little (block B r r) x) :=
  h.res_eq.symm.trans (solve_little h.regular).res_eq

end Rank2.Internal.Site
