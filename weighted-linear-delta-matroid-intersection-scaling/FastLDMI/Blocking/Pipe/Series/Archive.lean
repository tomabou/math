import FastLDMI.Blocking.Pipe.Series.Insertions

/-! The carried arrays and their logical state. The logical frame and screen are not runtime inputs. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

open Mosaic
namespace Archive

structure State (d : Curve.Sizes) (K : Type) where
  cache : Local d K
  pages : Pages d
  active : SetOf d
  colors : Index d → Index d

structure Context (d : Curve.Sizes) (K : Type) where
  frame : Memo.Frame (Index d) K
  allowed : SetOf d
  future : SetOf d

def blank (d : Curve.Sizes) : Tree.Pages d :=
  fun _ => Screen.blank d.side d.successes

def Safe (c : Context d K) (b : Tree.Pages d) :=
  b = blank d ∨ ∃ (V W : Type) (s : Screen d.side d.levels d.capacity V W K) (P S R : SetOf d),
    s.steps = d.successes ∧ s.table.width = d.trail ∧ s.Exact P S R b ∧ s.Good P S R ∧
      ∀ j ∈ c.allowed \ c.frame.S, j ∈ P \ S ∧ Backward s.table.value c.frame.A R c.frame.L j

def Correct (w : Local d K) (h : Curve.Balanced d) (c : Context d K) :=
  ∀ j ∈ c.allowed \ c.frame.S, ∀ i ∈ c.frame.L,
    (standard h).block i = (standard h).block j →
      Wall.cell (standard h) w j i = c.frame.A j i

def Cold (w : Local d K) (h : Curve.Balanced d) (J F : SetOf d) :=
  ∀ j ∈ J, ∀ i ∈ F, (standard h).block i = (standard h).block j →
    Wall.cell (standard h) w j i = 0

structure Ready (m : State d K) (h : Curve.Balanced d) (c : Context d K) : Prop where
  active : m.active = c.frame.rows
  colors : m.colors = c.frame.color
  valid : c.frame.valid
  reachable : PathSet c.frame.A c.allowed c.frame.S c.frame.L
  recorded : Safe c m.pages
  depth : Wall.height m.cache d.localRank
  kept : Correct m.cache h c
  late : Cold m.cache h (c.allowed \ c.frame.S) c.future

theorem blank_reload (l : Mosaic.Layout d.side d.levels d.capacity) (s : SetOf d) :
    Screen.reload l d.successes s (blank d) = blank d := by
  funext p
  simp [blank,Screen.reload,Screen.reset,Screen.blank]

end Archive

end
end FastLDMI.Blocking.Tree
