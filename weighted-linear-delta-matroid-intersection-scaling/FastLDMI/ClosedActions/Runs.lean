import FastLDMI.ClosedActions.Route
import FastLDMI.Window.Weak.Phase

/-! Build the route during the price passes. Continuing uses the actual previous store, remaining distance and reduced price. A header stores a tag and one or two references. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

abbrev Carried (V K : Type) := ℕ × Store V K × Route V K

def showRoute (v : Axis V) (β : MM.Bank) (p : Carried V K) : Flight.Output V K :=
  (p.1,p.2.1,route v β p.2.2)

def singleton (p : Saved V K) : Steps.Evaluation (Route V K) :=
  ⟨.one p,[.load,.allocate,.store,.store]⟩

def prepend (p : Saved V K) (r : Route V K) : Steps.Evaluation (Route V K) :=
  ⟨.more p r,[.load,.load,.allocate,.store,.store,.store]⟩

def runs (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) : ℕ → ℤ → ℕ → Store V K → MM.Result (Carried V K)
  | 0,c,d,x =>
    let a := bySize v β mate owner F t c d x
    let r := singleton a.value.2.2
    ⟨(a.value.1,a.value.2.1,r.value),a.cost+(12+r.events.length)⟩
  | k+1,c,d,x =>
    let m := min d (v.len+1)
    let a := bySize v β mate owner F t c m x
    if a.value.1 = m ∧ m < d then
      let z := runs v β mate owner F t k (c-m) (d-m) a.value.2.1
      let r := prepend a.value.2.2 z.value.2.2
      ⟨(a.value.1+z.value.1,z.value.2.1,r.value),a.cost+z.cost+(54+r.events.length)⟩
    else
      let r := singleton a.value.2.2
      ⟨(a.value.1,a.value.2.1,r.value),a.cost+(56+r.events.length)⟩

theorem runs_eq (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (k : ℕ) (c : ℤ) (d : ℕ) (x : Store V K) :
    interpret (showRoute v β) (runs v β mate owner F t k c d x) =
      Flight.runs v β mate owner F t k c d x := by
  induction k generalizing c d x with
  | zero =>
    rw [runs,Flight.runs,← bySize_eq]
    rfl
  | succ k ih =>
    simp only [runs,Flight.runs,← bySize_eq,← ih,interpret,exhibit]
    split <;> rfl

theorem joins_le (v : Axis V) (β : MM.Bank) (mate : V → V) (owner : V → Option V)
    (F t : Finset V) (k : ℕ) (c : ℤ) (d : ℕ) (x : Store V K) :
    (runs v β mate owner F t k c d x).value.2.2.joins ≤ k := by
  induction k generalizing c d x with
  | zero => exact le_rfl
  | succ k ih =>
    rw [runs]
    split
    · exact Nat.succ_le_succ (ih _ _ _)
    exact Nat.zero_le _

end
end FastLDMI.ClosedActions

/-! Return a store and the actual chain of batches. The chain is data, even when the algorithm returns after the first segment. -/

namespace FastLDMI.ClosedActions
open LDMI Gliding Arbor ClosedCapsule
open scoped Matrix
noncomputable section

variable {V T I W K : Type}
variable [DecidableEq V] [Field K] {b : ℕ}
variable [DecidableEq K]

def bill {A : Type} (p : Pulse A) : MM.Result A := ⟨p.val,p.time⟩

abbrev Piece (V K : Type) := Store V K × Route V K

def piece (v : Axis V) (β : MM.Bank) (z : Piece V K) :
    Store V K × Gliding.Weak.Action V K := (z.1,route v β z.2)

def program (β : MM.Bank) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V) (t : Finset V) (b : ℕ) :
    Pulse (Piece V K) := do
  let q ← Pulse.ref x.q
  let c ← Pulse.invoke (Gliding.Weak.phase q t v.indices)
  let F ← Gliding.Weak.rows v g t
  let y ← Pulse.invoke (runs v β mate owner F t b c b x)
  Pulse.snd y

theorem program_eq (β : MM.Bank) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V) (t : Finset V) (b : ℕ) :
    interpret (piece v β) (bill (program β v x mate owner g t b)) =
      bill (Gliding.Weak.program β v x mate owner g t b) := by
  simp only [program,Gliding.Weak.program,Flight.travel,bill,Pulse.bind_val,Pulse.bind_time,
    ← runs_eq]
  rfl

theorem program_value (β : MM.Bank) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V) (t : Finset V) (b : ℕ) :
    piece v β (program β v x mate owner g t b).val =
      (Gliding.Weak.program β v x mate owner g t b).val :=
  congrArg MM.Result.value (program_eq β v x mate owner g t b)

theorem program_time (β : MM.Bank) (v : Axis V) (x : Store V K)
    (mate : V → V) (owner : V → Option V) (g : V → V) (t : Finset V) (b : ℕ) :
    (program β v x mate owner g t b).time =
      (Gliding.Weak.program β v x mate owner g t b).time :=
  congrArg MM.Result.cost (program_eq β v x mate owner g t b)

end
end FastLDMI.ClosedActions
