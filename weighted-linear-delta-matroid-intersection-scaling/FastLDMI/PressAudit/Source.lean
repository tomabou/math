import FastLDMI.PressAudit.Cost
import FastLDMI.Global.Press.Core
import FastLDMI.Fen.Price

/-! Exact traces for the two forms of source access. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

open Global Global.Finder

/-- A finite array handle. Its length is in the array header. -/
structure Cells (K : Type) where
  n : ℕ
  row : Fin n → K

def empty (K : Type) : Cells K := ⟨0,Fin.elim0⟩

def wide [Zero K] (a : Cells K) : ℕ → K := Fen.widen a.row 0

theorem wide_empty [Zero K] : wide (empty K) = 0 := by
  funext i
  simp [wide,empty,Fen.widen]

/-- A newly retained scalar and a pointer, as constructed by the final
`Pulse.join r q` inside `Press.core`. -/
abbrev Head (K : Type) := K × Cells K

def unshift [Zero K] (s : Head K) := Press.shifted s.1 (wide s.2)

abbrev Sheet (U K : Type) := (U → K) × Head K
abbrev Input (V K : Type) := (V → K) × Cells K
def sheet [Zero K] (s : Sheet U K) : Heavy.Signal U K := (s.1,unshift s.2)
def signal [Zero K] (s : Input V K) : Heavy.Signal V K := (s.1,wide s.2)
def series [Zero K] (s : List K × Cells K) := (s.1,wide s.2)

/-- The finite pointer and length are prebound in this inner loop. -/
def bounded [Zero K] (a : Cells K) (i : ℕ) : Evaluation K :=
  if h : i < a.n then ⟨a.row ⟨i,h⟩,[.compare,.branch,.fetch]⟩
  else ⟨0,[.compare,.branch,.literal]⟩

theorem bounded_ok [Zero K] (a : Cells K) (i : ℕ) :
    events (bounded a i) = charge (Pulse.read (wide a) i) := by
  simp only [bounded,wide,Fen.widen,events,charge,Pulse.read]
  split <;> rfl

/-- The caller holds the output directory, column index and source key
in registers. The seven shared instructions access the directory and
source pointer, tail and length, take the predecessor, compare with zero
and branch. The zero branch copies the head through a temporary. -/
def sample [Zero K] (u : W → Sheet U K) (j : W) (k : ℕ) : Evaluation K :=
  let r := u j
  let s := r.2
  let a := s.2
  let n := a.n
  let i := k.pred
  let pre : List Event := [.fetch,.load,.load,.load,.index,.compare,.branch]
  if k = 0 then ⟨s.1,pre ++ [.load,.store,.load]⟩
  else if h : i < n then ⟨a.row ⟨i,h⟩,pre ++ [.compare,.branch,.fetch]⟩
  else ⟨0,pre ++ [.compare,.branch,.literal]⟩

def sampleSite (u : W → Heavy.Signal U K) (j : W) (k : ℕ) := do
  let r ← Pulse.read u j
  let z ← Pulse.snd r
  Pulse.read z k

theorem sample_ok [Zero K] (u : W → Sheet U K) (j : W) (k : ℕ) :
    events (sample u j k) = charge (sampleSite (fun i => sheet (u i)) j k) := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [events,sample,charge,sampleSite,Pulse.bind_val,Pulse.bind_time,Pulse.read,
      Pulse.snd,sheet,unshift,wide,Fen.widen,Press.shifted,Nat.pred_succ,
      Nat.succ_ne_zero,if_false]
    split <;> rfl

theorem sample_time [Zero K] (u : W → Sheet U K) (j : W) (k : ℕ) :
    (sample u j k).events.length = 10 := by
  change (events (sample u j k)).cost = 10
  rw [sample_ok]
  rfl

end
end FastLDMI.PressAudit
