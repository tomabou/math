import FastLDMI.Execution.Expression.Correct
import FastLDMI.Numeric.Entry.Tasks

/-! # Materialization and storage receipts at first and subsequent digits -/

namespace FastLDMI.CallTree
open Numeric Numeric.Dispatch Numeric.Entry Steps
set_option maxHeartbeats 120000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 2600

variable {K X : Type} [Field K] {m i : ℕ} {C : StorageOps m i K X}
  {E : ChartEngine m i K X} {h : 0 < m}


/-- A nested execution at its actual input. -/
structure Paid {A B : Type} (r : Scaling.Task A B) (x : A) where
  result : B
  ticks : ℕ
  run : r x result ticks

theorem Paid.unique {A B : Type} {r : Scaling.Task A B} {x : A}
    (a b : Paid r x) (d : r.Deterministic) : a = b := by
  cases a with
  | mk _ _ p =>
    cases b with
    | mk _ _ q =>
      obtain ⟨rfl,rfl⟩ := d p q
      rfl

/-- Distinguish the sign digit, which has no previous store, from a
refinement whose old support and store form part of the input. -/
inductive Source (m i : ℕ) (K X : Type) where
  | first (x : Input i K)
  | next (x : NextInput m i K X)

abbrev Reply (m i : ℕ) (X : Type) := Scaling.Answer i (ChartNode m i X)
abbrev Launch (m i : ℕ) (K : Type) := Scaling.Arg (Seed m i K) i

def signSeed (h : 0 < m) (x : Input i K) : Evaluation (Seed m i K) :=
  runEntry (Entry.Code.First.program K i h) x

def carrySeed (x : NextInput m i K X) (f : Canopy (Fin m) (Fin i) K) :
    Evaluation (Seed m i K) :=
  runEntry (Entry.Code.Carry.program K m i) (f,x.2.1,x.1.2.2)

theorem signSeed_exact (h : 0 < m) (x : Input i K) :
    (signSeed h x).Emits (Entry.Code.First.result h x)
      ((Entry.Code.First.program K i h).time x) :=
  entry_exact (Entry.Code.First.program K i h) x

theorem carrySeed_exact (x : NextInput m i K X) (f : Canopy (Fin m) (Fin i) K) :
    (carrySeed x f).Emits (Entry.Code.Carry.result (StorageOps.refineInput x f))
      ((Entry.Code.Carry.program K m i).time (StorageOps.refineInput x f)) :=
  entry_exact (Entry.Code.Carry.program K m i) (StorageOps.refineInput x f)

/-- The forest and mount task inputs are linked by the actual
entry computation. A first digit has no forest call. -/
inductive MaterialAt (C : StorageOps m i K X)
    (sign : Input i K → Evaluation (Seed m i K))
    (carry : NextInput m i K X → Canopy (Fin m) (Fin i) K → Evaluation (Seed m i K)) :
    Source m i K X → Type where
  | first (x : Input i K)
      (install : Paid C.mount ((sign x).value,x.2)) :
      MaterialAt C sign carry (.first x)
  | next (x : NextInput m i K X) (release : Paid C.forest x.2.2.raw)
      (install : Paid C.mount ((carry x release.result).value,x.1.2)) :
      MaterialAt C sign carry (.next x)

abbrev Material (C : StorageOps m i K X) (h : 0 < m) :=
  MaterialAt C (signSeed h) carrySeed

namespace Material

variable {s : Source m i K X}

def seed : Material C h s → Evaluation (Seed m i K)
  | .first x _ => signSeed h x
  | .next x r _ => carrySeed x r.result

def args : Material C h s → Launch m i K
  | .first x _ => ((signSeed h x).value,x.2)
  | .next x r _ => ((carrySeed x r.result).value,x.1.2)

def mounted (a : Material C h s) : Paid C.mount a.args :=
  match a with
  | .first _ e => e
  | .next _ _ e => e

def output (a : Material C h s) : ChartNode m i X :=
  ⟨a.seed.value.tree,a.mounted.result⟩

theorem unique (d : C.Determinate) (a b : Material C h s) : a = b := by
  cases a with
  | first _ e =>
    cases b with
    | first _ f =>
      obtain rfl := Paid.unique e f d.mount
      rfl
  | next _ r e =>
    cases b with
    | next _ u f =>
      obtain rfl := Paid.unique r u d.forest
      obtain rfl := Paid.unique e f d.mount
      rfl

end Material

end FastLDMI.CallTree
