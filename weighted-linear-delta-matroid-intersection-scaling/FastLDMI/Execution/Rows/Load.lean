import FastLDMI.Execution.Rows.Widths

/-! # Read a packed vector of valid column numbers without a range test -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

variable {V W K : Type} [DecidableEq V] {v : Axis V}

/-- The finite address has the same bits as the count. Its bound lives
in Prop. This view applies to a stored vector of counts. -/
def columns (f : V → ℕ) (a : ∀ i, Serves v (f i)) : V → Fin (v.len+1) :=
  fun i => ⟨f i,Nat.lt_succ_of_le (serves_iff.mp (a i))⟩

abbrev Cells (v : Axis V) (W K : Type) := Table v (Option (Item V W K))

def head (t : Cells v W K) (fallback : Spoke.Cell V K) (a : V → Fin (v.len+1))
    (i : V) := do
  let j ← Pulse.read a i
  let o ← get t i j
  Pulse.cases o (fun _ => ref fallback) (fun e => ref e.cell)

theorem head_eq (r : Register V W K) (fallback : Spoke.Cell V K)
    (f : V → ℕ) (a : ∀ i, Serves v (f i)) (i : V) :
    head (limit v r) fallback (columns f a) i = atHead r fallback f i := rfl

def loadCells (v : Axis V) (q : V → ℤ) (h : V) (a : V → Fin (v.len+1))
    (t : Cells v W K) := do
  let fallback ← Spoke.newborn K v q h
  tab v (head t fallback a)

theorem load_eq (r : Register V W K) (q : V → ℤ) (h : V)
    (f : V → ℕ) (a : ∀ i, Serves v (f i)) :
    loadCells v q h (columns f a) (limit v r) = Slate.load v q h f r := by
  have e : ∀ b, head (limit v r) b (columns f a) = atHead r b f :=
    fun b => funext (head_eq r b f a)
  simp only [loadCells,Slate.load,e]

end
end FastLDMI.Global.Slate.Rows

