import FastLDMI.Execution.Steps.Duration

/-! Read the two mutable arrays through their current handles. Initially
neither has a pending change. At each iteration the unvisited cells still
have their old values. The parent read remains valid even after its cell
has been visited, because that slot was already marked. -/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

theorem tick_ext {A : Type} {p q : Tick A} (a : p.val = q.val) (b : p.time = q.time) :
    p = q := by
  cases p
  cases q
  cases a
  cases b
  rfl

theorem slot (d : Axis V) (D : Data V K)
    (hp : a.2 (s.tag i) = s.first (s.tag i))
    (hz : a.1 j = s.seen j) (hf : a.2 j = s.first j) :
    Tick.run (fresh d K) (((D,readAt s a),i),j) = Tick.run (fresh d K) (((D,s),i),j) :=
  tick_ext (next hp hz hf) (congrArg (1 + ·) (duration d D hp hz))

/-- A handle contains no copy of the two mutable arrays. They are overlaid
with the accumulator at every call. -/
def skeleton (s : State V K) : State V K :=
  { s with seen := fun _ => false, first := fun _ => none }

def applyHere (d : Axis V) (D : Data V K) (h : State V K) (i : V) (a : Ledger V) (j : V) :=
  mark d D (readAt h a) i a j

theorem one (d : Axis V) (D : Data V K)
    (hp : a.2 (s.tag i) = s.first (s.tag i))
    (hz : a.1 j = s.seen j) (hf : a.2 j = s.first j) :
    applyHere d D (skeleton s) i a j = mark d D s i a j := by
  change mark d D (readAt s a) _ _ _ = _
  unfold mark
  rw [slot d D hp hz hf]

theorem marked (d : Axis V) (D : Data V K) (s : State V K) (i j : V) (a : Ledger V) :
    (mark d D s i a j).val =
      (Function.update a.1 j ((s.commit D i).seen j),
       Function.update a.2 j ((s.commit D i).first j)) := by
  simp only [mark,Tick.bind_val,Tick.run_val,Tick.pulse,Tick.pair,Pulse.join,Pulse.put]

end FastLDMI.Steps.ActiveRow
