import FastLDMI.Blocking.Pipe.Series.AfterEvolve

/-! An unannounced future row is zero in the two targets and lies beyond all pivot labels. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Cold
open MM.Schur
open Numeric.Power.Drive
variable {f : Fin k → Fin N} {σ τ : Fin N} {A : Table N K} {a b : Fin N → K}
    {l : Mosaic.Layout n ℓ N} {w : Wall.Data ℓ N K} {r₀ : Drive.Input N V W K}
    {F : Flags N}

structure Late (P : Finset (Fin N)) (a b : Fin N → K) (i : Fin N) : Prop where
  order : ∀ j ∈ P, j < i
  left : a i = 0
  right : b i = 0

theorem zero_panel (h : Drive.Selected f S P σ τ) (e : Late P a b u) (o : Tri A) (j : Fin k) :
    Drive.panel f A a b σ τ u j = 0 := by
  have w := e.order _ (h.mem j)
  simp [Drive.panel,Drive.gain,Drive.target,w.ne',o _ _ w.le,e.left,e.right,ite_apply]

theorem zero_row (h : Drive.Selected f S P r₀.first r₀.second)
    (e : Late P r₀.start r₀.finish u) (o : Tri r₀.raw) (s : MM.Seed) (j : Fin k) :
    Drive.Input.coefficients s r₀ f u j = 0 := by
  rw [Drive.Input.coefficients,Matrix.mul_apply]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (zero_panel h e o i) _

theorem turn_late (g : Permit θ N q C) (y : n*n ≤ L + N*q*z)
    (m : Wall.height w n) (h : MM.Schur.mask F ∩ S = {r₀.first,r₀.second})
    (e : r₀.first ≠ r₀.second) (t : Tri r₀.raw)
    (r : Late (MM.Schur.mask F) r₀.start r₀.finish u)
    (v : Fin N) (o : l.block u = l.block v) :
    Wall.cell l (Drive.Input.turn θ l z r₀ w F).value v u = Wall.cell l w v u := by
  have a := Drive.Input.selection h e
  simp only [Drive.Input.turn,Drive.Input.motion_value g.square a.positive]
  rw [(Wall.amend_ok g l a.injective m y _ _).2 _ _ o.symm]
  simp [Wall.change,zero_row a r t]

end Cold

end
end FastLDMI.Blocking.Tree
