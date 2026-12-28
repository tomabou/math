import GMP.Near.Pure.Probe
import GMP.Near.Scale.Owners

/-!
# Catalog operations with a single shared external store

Each operation returns the whole external store. This permits
several catalogs and the scalar controller to use the same store
without making a copy of any table.
-/

namespace GMP.Near.Engine

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode
open GMP.Near.Catalog
open GMP.Near.Short (Columns Menu)

structure Ports (E : Type) where
  read : Bins.Access E
  pick : Short.Picker E
  gate : Bins.Gate E
  filter : Filter.Pack E

variable {E D T H : Type} {k : ℕ} {p : Method k}

abbrev Frozen (p : Method k) (T : Type) := Resident p ℕ T
abbrev Live (p : Method k) (H : Type) := Working p ℕ H
abbrev Prompt (k : ℕ) := Ticket k Columns

def load (p : Method k) (l : Local E D T H Columns) (v : Allocation k E D) :
    Run (Frozen p T × E) :=
  let y := prepare p l v
  (out y.1,y.2)

def beginEpoch (p : Method k) (l : Local E D T H Columns) (a : Ports E)
    (v : (ℕ × ℕ) × Frozen p T × E) : Run (Live p H × E) :=
  let y := activate p l a.pick a.gate (v.1,put v.2)
  (get y.1,y.2)

def endEpoch (p : Method k) (l : Local E D T H Columns)
    (v : Live p H × E) : Run (Frozen p T × E) :=
  let y := release p l (set v)
  (out y.1,y.2)

def probe (p : Method k) (l : Local E D T H Columns) (a : Ports E)
    (v : Prompt k × Live p H × E) : Run ((Live p H × E) × ℕ) :=
  let y := ask p l a.read (v.1,set v.2)
  ((get y.1.1,y.1.2),y.2)

theorem checkedLoad (p : Method k) (l : Local E D T H Columns) :
    Checked Bit (load p l) :=
  .output (checkedPrepare p l) outMove

theorem checkedBegin (p : Method k) (l : Local E D T H Columns) (a : Ports E) :
    Checked Bit (beginEpoch p l a) :=
  .output (.input (.split .arg putMove) (checkedActivate p l a.pick a.gate)) getMove

theorem checkedEnd (p : Method k) (l : Local E D T H Columns) :
    Checked Bit (endEpoch p l) :=
  .output (.input setMove (checkedRelease p l)) outMove

theorem checkedProbe (p : Method k) (l : Local E D T H Columns) (a : Ports E) :
    Checked Bit (probe p l a) :=
  .output (.input (.split .arg setMove) (checkedAsk p l a.read))
    (.comp .snd (.split getMove .arg))

end GMP.Near.Engine
