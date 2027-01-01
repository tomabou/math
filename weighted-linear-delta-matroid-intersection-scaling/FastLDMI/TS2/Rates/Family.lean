import FastLDMI.TS2.Rates.Kernels

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Rates
open Numeric.Dispatch Scaling
set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {N a m h c E T n k l i b r u v f M H L C D : ℕ}
  {δ γ ε : ℝ} {q : Global.Arithmetic δ}

open Recursive (Labels)

/-- The input pairing is encoded by the left and right halves of a single
axis. The representation maps are the direct sum index and its inverse. -/
def strip (β : MM.Bank) (m k : ℕ) (t : ℕ × ℕ) : Strip.Rig (Fin k) (Labels m) :=
  ⟨m+m,k,.sum (Strip.fin m) (Strip.fin m),Strip.fin k,finSumFinEquiv,Equiv.refl _,
    t.2,t.1,β⟩

def first (m : ℕ) : Fin (rows m) := ⟨0,(row_bounds m).1⟩

abbrev Service (K : Type) :=
  ∀ m, Strip.Rig (Fin (rows m)) (Labels m) → Oracle.Ask m (rows m) K

def pack (g : MM.Kernels) (a : ℕ) (o : Service K) (m : ℕ) (t : ℕ × ℕ) :
    Local.Sheet K m :=
  let p := strip g.menu m (rows m) t
  ⟨strip g.menu m m t,Select.solve p g.wide (Strip.fin m) a (first m) (o m p)⟩

def desk (g : MM.Kernels) (N a : ℕ) (o : Service K) : Local.Desk K :=
  ⟨g.wide,g.menu,Scalar.tune N,pack g a o⟩

def family (g : MM.Kernels) : Factory where
  β := g.menu
  ordinary := fun _ _ _ N m => desk g N (block m) (fun _ p => Oracle.light p)
  weighted := fun _ _ _ N a t => desk g N a (fun i _ => t i)

def params (N m : ℕ) := (depth N,stride m)

theorem Account.strip_limit (x : Account q N h C L) (s : m ≤ 12*N)
    (k : ℕ) (j : k ≤ rows m) (K : Type) [Field K] :
    Strip.Limit (strip q.kernels.menu m k (params N m)) K (rows m) (3*C) := by
  obtain ⟨z,y⟩ := row_bounds m
  exact Strip.limits q.valid.menu q.fleet.sign z
    (show m+m ≤ rows m by unfold rows; omega) j (quarter_cover _) (strip_cover m)
    (tree_levels s) (x.localize s y).2 K

theorem Account.front (x : Account q N h C L) (p : 0 < m) (s : m ≤ 12*N)
    (K : Type) [Field K] :
    Front.Fit q.kernels.wide K m (9*C*quarter (rows m)) :=
  Front.report_bounded q.valid.schur q.fleet.sign K p (show 3*m ≤ rows m by unfold rows;omega)
    (quarter_cover _) (x.localize s (row_bounds m).2).1

end Rates
end
end FastLDMI.TS2
