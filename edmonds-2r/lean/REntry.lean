import RInput
import RGrid
import RInit
import UEntry

/-!
# Realizations of the three public algorithms

The external environment supplies only dimensions. The constant and
variable matrices occupy consecutive row-major sheets. An optional
grid follows the last sheet. The rational and no-grid algorithms
build their own grids.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform Edmonds

variable {E : Type} {γ : Env E} {m n p : E → ℕ}

def Num.cells (hm : Num γ m) (hn : Num γ n) (hp : Num γ p) :
    Num γ (fun w => nCells (m w) (n w) (p w)) :=
  hm.succ.mul (hn.mul hp)

def Num.degree (hu : Num γ n) : Num γ (fun w => degreeBound (n w)) :=
  ((Num.lit 10).pow 64).mul (hu.succ.pow 47)

def VRead.address (γ : Env E) (I : E → Type) [∀ w, Ix (I w)] :
    V γ (fun w => (Uniform.address : I w → Slot)) :=
  fun {_ _ _} _ _ a => Num.cell a

namespace Makes

def supplied (hm : Num γ m) (hn : Num γ n) (hp : Num γ p) :
    Makes γ (fun w => Job.supplied (m w) (n w) (p w)) (fun _ => answer) := by
  unfold Job.supplied
  refine solve hm hn hp ?_ ?_
  · intro T ε τ t i h
    exact Num.cell h
  · intro T ε τ t i h
    exact ((hm.cells hn hp).sub t |>.add h).cell

def rational (hm : Num γ m) (hn : Num γ n) (hp : Num γ p) :
    Makes γ (fun w => Job.rational (m w) (n w) (p w)) (fun _ => answer) := by
  unfold Job.rational
  refine (rationalGrid hm.grid).bind ?_
  intro D δ σ s g hg
  exact solve (hm.sub s) (hn.sub s) (hp.sub s) (VRead.address δ _) hg.vec

def auxiliary (hm : Num γ m) (hn : Num γ n) (hp : Num γ p) :
    Makes γ (fun w => Job.auxiliary (m w) (n w) (p w)) (fun _ => answer) := by
  unfold Job.auxiliary
  refine (powerGrid hm.grid (hm.cells hn hp).cell).bind ?_
  intro D δ σ s g hg
  exact solve (hm.sub s) (hn.sub s) (hp.sub s) (VRead.address δ _) hg.vec

def arbitrary (hm : Num γ m) (hn : Num γ n) (hp : Num γ p) :
    Makes γ (fun w => Job.arbitrary (m w) (n w) (p w)) (fun _ => answer) :=
  (auxiliary hm hn hp).runAux (hm.size hn hp).degree (hm.cells hn hp)

end Makes
end SymbolicRank.Indexed
