import NR15.Flag.Trim
import NR15.Flag.StaticMassRead
import NR15.Flag.BlockQuery

/-! Small residual program. In the one-color mode, exclude white
writes before applying the program on many external rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Roster
open NR53 NR15.Root.Flag NR15.Root.DNS Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j : ℕ} {x : Wires.Flagged F} {d : Bool}
    {ι : Type} {T : ι → ℝ}
    {m : Mem F} {a : Mem ℕ}

def focus (x : Wires.Flagged F) (d : Bool) :=
  if d then Wires.dense x else Wires.plain x

def extra (x : Wires.Flagged F) (d : Bool) :=
  if d then Trim.pick (Wires.outside x,Wires.palette x.1) else Wires.outside x

def fork (x : Wires.Flagged F) (d : Bool) (a : Mem ℕ) : Query F :=
  ((focus x d, Choice.some (extra x d)),((fun _ => 0),0),a)

def relevant (x : Wires.Flagged F) (d : Bool) (i : ℕ) :=
  d = false ∨ Wires.palette x.1 i = true

theorem keys {S : Finset ℕ} (h : Stack.Lists (Wires.outside x) S) :
    Choice.keys (Query.list (fork x d a)) = S.filter (relevant x d) := by
  rw [fork,Query.list,Choice.some_keys]
  cases d
  · ext j
    simp only [extra,Bool.false_eq_true,↓reduceIte,h.1,mem_filter,relevant,true_or,and_true]
  · rw [extra,ite_eq_left rfl,(Trim.lists (z:=(Wires.outside x,Wires.palette x.1)) h).1]
    ext j
    simp [relevant]

theorem query_paid {b : ι → Wires.Flagged F × Bool × Mem ℕ}
    (u : Budget T) (h : ∀ i, ((Wires.outside (b i).1).1:ℝ) ≤ T i) :
    Paid F b (fun i => fork (b i).1 (b i).2.1 (b i).2.2) T := by
  let D := Wires.Flagged F × Bool × Mem ℕ
  let v := fun z : D => (Wires.outside z.1,Wires.palette z.1.1)
  let w := fun z : D × Ids =>
    ((focus z.1.1 z.1.2.1, Choice.some (if z.1.2.1 then z.2 else Wires.outside z.1.1)),
      ((fun _ : ℕ => (0:F)),0),z.1.2.2)
  have e := ((show Fixed F v by unfold v; circuit).paid b u).seq (Trim.paid_pick u h)
  exact (Paid.input.pair e).thenFixed (show Fixed F w by unfold w; circuit) u

end NR15.Flag.Roster
