import FastLDMI.Execution.Steps.Visit
import FastLDMI.Execution.Steps.Driver

/-! Three operations on a handle, an ordered pair of handles, and a cell.
Each includes the jump from the extended driver to Pulse. -/

namespace FastLDMI.Steps.ActiveRow
open Spoke
variable {V A B : Type}

def take (x : A) : Evaluation A := ⟨x,[.jump,.load]⟩
def pack (x : A) (y : B) : Evaluation (A × B) :=
  ⟨(x,y),[.jump,.load,.load,.store,.store]⟩
def place [DecidableEq V] (a : V → A) (i : V) (x : A) : Evaluation (V → A) :=
  ⟨Function.update a i x,[.jump,.load,.load,.load,.store]⟩

theorem take_ok (x : A) : Matches (take x) (Tick.plain x) := ⟨rfl,rfl⟩
theorem pack_ok (x : A) (y : B) : Matches (pack x y) (Tick.pair x y) := ⟨rfl,rfl⟩
theorem place_ok [DecidableEq V] (a : V → A) (i : V) (x : A) :
    Matches (place a i x) (Tick.pulse (Pulse.put a i x)) := ⟨rfl,rfl⟩

end FastLDMI.Steps.ActiveRow

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

def revise (d : Axis V) (D : Data V K) (h : State V K) (i : V) (a : Ledger V) (j : V) :=
  (runScan (fresh d K) (((D,readAt h a),i),j)).call.compose fun z =>
    (place a.1 j z.1).compose fun p =>
      (place a.2 j z.2).compose fun q =>
        pack p q

theorem revise_ok (d : Axis V) (D : Data V K) (h : State V K) (i : V) (a : Ledger V) (j : V) :
    Matches (revise d D h i a j) (applyHere d D h i a j) := by
  unfold revise applyHere mark
  refine Matches.thenDo (tick_exact _ _) ?_
  refine Matches.thenDo (place_ok _ _ _) ?_
  exact Matches.thenDo (place_ok _ _ _) (pack_ok _ _)

def changeRows (d : Axis V) (D : Data V K) (s : State V K) (i : V) (l : List V) :=
  iterate (revise d D (skeleton s) i) (s.seen,s.first) l

theorem changeRows_ok (d : Axis V) (w : s.Valid M) (q : s.waits D i) (n : l.Nodup) :
    Matches (changeRows d D s i l) (putAll d D s i l) := by
  rw [←sweep_exact d w q n]
  exact iterate_ok (revise_ok d D (skeleton s) i) _ _

end FastLDMI.Steps.ActiveRow
