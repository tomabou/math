import FastLDMI.Numeric.Dynamic.Rules

/-!
# The fixed-price doubling program

The cap is stored as a natural number and a parity bit. Preparing the
arguments, testing a gain and updating the cap are scalar programs.
The attempted search returns a new physical state and the number of
terminal pairs consumed. A zero count exits the loop.
-/

open LDMI LDMI.Check

namespace FastLDMI.Numeric.Dynamic.Doubling

open Machine Dispatch Scaling

abbrev Inp := ℕ × ℕ × ℕ × Bool

def goal (x : Inp) :=
  if x.2.2.2 then 2*(x.2.2.1*x.2.2.1) else x.2.2.1*x.2.2.1

def limit (x : Inp) :=
  if x.2.1 ≤ x.1*x.2.2.1 then x.2.1 else x.1*x.2.2.1

def code : Prog (fun x : Inp => (goal x,limit x)) :=
  let r := (Prog.copy (A:=Inp)).snd.snd.fst
  let flag := (Prog.copy (A:=Inp)).snd.snd.snd
  let ceiling := (Prog.copy (A:=Inp)).snd.fst
  let size := Prog.times (Prog.copy (A:=Inp)).fst r
  let sq := Prog.times r r
  Prog.pair
    (Prog.branch (Prog.eq .bool flag (Prog.flag true)) (Prog.times (Prog.low 2) sq) sq)
    (Prog.branch (Prog.le ceiling size) ceiling size)

def change (x : Inp) :=
  if x.1 = x.2.1 then
    if x.2.2.2 then (2*x.2.2.1,false) else (x.2.2.1,true)
  else (1,false)

def changeCode : Prog change :=
  let full := Prog.eq .nat (Prog.copy (A:=Inp)).fst (Prog.copy (A:=Inp)).snd.fst
  let odd := Prog.eq .bool (Prog.copy (A:=Inp)).snd.snd.snd (Prog.flag true)
  let r := (Prog.copy (A:=Inp)).snd.snd.fst
  Prog.branch full (Prog.branch odd
    (Prog.pair (Prog.times (Prog.low 2) r) (Prog.flag false))
    (Prog.pair r (Prog.flag true))) (Prog.pair (Prog.low 1) (Prog.flag false))

def guardCode : Prog (fun x : ℕ => decide (x = 0)) := Prog.eq .nat Prog.copy (Prog.low 0)

variable {t m : ℕ} {X I : Type}

abbrev Attempt (t m : ℕ) (X : Type) :=
  Task (HeapTree t m × X × ℕ × ℕ) (X × ℕ)

def header (D : Data (Fin t) I) (q : Cap) :=
  eval code (D.M,D.ceiling,q.root,q.odd)

theorem header_value (D : Data (Fin t) I) (q : Cap) :
    (header D q).out = (q.goal,Chart.capBound D q) := by
  simp [header,eval,goal,limit,Chart.capBound,Cap.goal,pow_two,min_def]

def next (q : Cap) (g : ℕ) := eval changeCode (g,q.goal,q.root,q.odd)

theorem next_value (q : Cap) (g : ℕ) :
    (next q g).out = ((Chart.afterCap q g).root,(Chart.afterCap q g).odd) := by
  simp [next,eval,change,Chart.afterCap,Cap.up,start]
  split_ifs <;> rfl

/-- Two reads each for the cap, dimension settings and state,
four argument writes and one call, then two return-field reads
and the exit decision. -/
def overhead (D : Data (Fin t) I) (q : Cap) (g : ℕ) :=
  6 + (header D q).ticks + 4 + 1 + 2 + guardCode.time g + 1

/-- On a retry the new cap and state are written and the loop restarts. -/
def advance (q : Cap) (g : ℕ) := (next q g).ticks + 3 + 1

theorem overhead_le (D : Data (Fin t) I) (q : Cap) (g : ℕ) :
    overhead D q g + advance q g ≤ 512 := by
  have a : (header D q).ticks ≤ 256 :=
    (code.time_le _).trans (by decide)
  have b : (next q g).ticks ≤ 128 :=
    (changeCode.time_le _).trans (by decide)
  have c : guardCode.time g ≤ 32 := (guardCode.time_le _).trans (by decide)
  unfold overhead advance
  omega

/-- The arguments in a call are the output of the header program. -/
def call (D : Data (Fin t) I) (run : Attempt t m X) (B : HeapTree t m)
    (x : X) (q : Cap) (y : X) (g p : ℕ) :=
  run (B,x,(header D q).out) (y,g) p

inductive Loop (D : Data (Fin t) I) (run : Attempt t m X) (B : HeapTree t m) :
    X → Cap → X → ℕ → Prop where
  | finish {x q y p} (go : call D run B x q y 0 p) :
      Loop D run B x q y (overhead D q 0 + p)
  | more {x q v g p y a} (go : call D run B x q v g p) (pos : 0 < g)
      (tail : Loop D run B v (Chart.afterCap q g) y a) :
      Loop D run B x q y (overhead D q g + p + advance q g + a)

def batch (D : Data (Fin t) I) (run : Attempt t m X) : Task (HeapTree t m × X) X :=
  fun p y a => ∃ k, Loop D run p.1 p.2 start y k ∧ a = 4+k+1

variable {D : Data (Fin t) I} {run : Attempt t m X} {B : HeapTree t m}
    {x y v : X} {q : Cap} {a c : ℕ}

theorem Loop.unique (det : Task.Deterministic run)
    (h : Loop D run B x q y a) (k : Loop D run B x q v c) : y = v ∧ a = c := by
  induction h generalizing v c with
  | finish go =>
    cases k with
    | finish work =>
      obtain ⟨eq,rfl⟩ := det go work
      exact ⟨(Prod.mk.inj eq).1,rfl⟩
    | more work pos =>
      have eq := (Prod.mk.inj (det go work).1).2
      omega
  | more go pos _ ih =>
    cases k with
    | finish work =>
      have eq := (Prod.mk.inj (det go work).1).2
      omega
    | more work _ tail =>
      obtain ⟨eq,rfl⟩ := det go work
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem deterministic (det : Task.Deterministic run) :
    Task.Deterministic (batch D run) := by
  rintro ⟨B,x⟩ y z a c ⟨p,h,rfl⟩ ⟨r,k,rfl⟩
  obtain ⟨rfl,rfl⟩ := h.unique (run:=run) det k
  exact ⟨rfl,rfl⟩

end FastLDMI.Numeric.Dynamic.Doubling
