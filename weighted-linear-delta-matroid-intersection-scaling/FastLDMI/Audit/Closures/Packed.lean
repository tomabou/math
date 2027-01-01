import FastLDMI.Blocking.Pipe.Scalar.PackDense
import FastLDMI.Audit.Closures.Compact

/-!
# Numeric.pack exposes the paid length to later loops

The existing `produce 2` passes the array reference and its size. The
physical refinement reuses the scalar compaction pass, after the paid
length scan. Its writes count is bounded by the `pushFront` allowance.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Sized
open FastLDMI.Audit.Closures Control
open MM (Result Mat)
variable {V W K : Type} {n k j : ℕ}

def own (x : Fin n → V) (m : ℕ) (h : m = n) : Block V :=
  ⟨m,fun i => x (Fin.cast h i)⟩

theorem own_same (x : Fin n → V) (m : ℕ) (h : m = n) :
    own x m h = ⟨n,x⟩ := by subst m; rfl

def carry (xs : List V) : Result (Block V) :=
  let d := lengthRun xs
  let a := pushFront xs
  ⟨own a.value d.value (length_value xs),
    callWith 1+d.cost+1+arith1+callWith 2+a.cost+produce 2⟩

theorem carry_exact (xs : List V) :
    carry xs = ⟨⟨xs.length,(pack xs).value⟩,(pack xs).cost⟩ := by
  simp only [carry,own_same,pack]

def writeCells (xs : List V) (old : ℕ → Option V) : Result (ℕ × (ℕ → Option V)) :=
  let d := lengthRun xs
  let a := write old xs 0
  ⟨(d.value,a.result.2),callWith 1+d.cost+1+arith1+callWith 2+a.time+produce 2⟩

theorem push_floor (xs : List V) :
    (Arms.Coordinates.compact xs).time ≤ (pushFront xs).cost := by
  induction xs with
  | nil => exact (show 3 ≤ 4 by decide)
  | cons x xs ih =>
    rw [Arms.Coordinates.compact,pushFront]
    change (Arms.Coordinates.compact xs).time + 8 ≤ 3+5+(pushFront xs).cost+1+1+3
    omega

theorem write_ok (xs : List V) (old : ℕ → Option V) :
    let w := writeCells xs old
    let t := carry xs
    w.value.1 = t.value.1 ∧ (∀ j : Fin t.value.1, w.value.2 j.val = some (t.value.2 j)) ∧
      w.cost ≤ t.cost := by
  obtain ⟨e,_,q⟩ := FastLDMI.Audit.Closures.write_ok old xs 0
  rw [collect_exact xs] at e q
  dsimp only at e q ⊢
  rw [carry_exact xs]
  simp only [Nat.zero_add,Arms.Coordinates.compact_result] at q
  simp only [writeCells,length_value,e,pack,pushFront_value,true_and]
  have g := push_floor xs
  exact ⟨q,by omega⟩

end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Sized
