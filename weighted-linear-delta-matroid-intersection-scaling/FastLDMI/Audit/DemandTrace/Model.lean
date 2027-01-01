import FastLDMI.Global.Cache.Report
import FastLDMI.Global.Concrete.Search
import FastLDMI.Audit.Harvest.Core

namespace FastLDMI.Audit.DemandTrace
open LDMI Global Arbor Global.Finder HarvestTrace
noncomputable section

set_option linter.unusedSectionVars false
variable {T I K A B : Type} {n : ℕ} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K]

/-- The public setup chooses precisely these data before evaluating
either of the two demand instructions. -/
structure Device (T I K : Type) (n : ℕ) where
  rig : Cache.Rig T I K n
  settings : Platter.Concrete.Settings (Axes T I) K
  terms : Axis T
  pairs : Axis I
  catalog : Compressed.Catalog
  valid : Platter.Concrete.Functional catalog
  width : ℕ

def make (r : Cache.Rig T I K n) (d : Platter.Concrete.Settings (Axes T I) K)
    (tt : Axis T) (ii : Axis I) {h : Compressed.Catalog} (u : Platter.Concrete.Functional h)
    (w : ℕ) : Device T I K n := ⟨r,d,tt,ii,h,u,w⟩

abbrev Arg (T I K : Type) := Batch.Plain T I K (Platter.Cache (Axes T I))

/-- The data fields of each call are the operands supplied by the
preceding steps. In particular no arbitrary fee or output appears here. -/
inductive Item (T I K : Type) where
  | scalar : Steps.Event → Item T I K
  | plan : Item T I K
  | form : (Axes T I → Axes T I) → Store (Axes T I) K → Square T I K →
      (Axes T I → Spoke.Cell (Axes T I) K) → ℕ → Item T I K
  | routine : Slots (Axes T I) → Finset (Axes T I) → Arg T I K → Item T I K

variable (c : Device T I K n)

def request (s : Slots (Axes T I)) (H : Finset (Axes T I)) :=
  Platter.routine (K:=K) c.terms c.pairs c.settings.axis c.catalog c.width s H

def dispatch (s : Slots (Axes T I)) (H : Finset (Axes T I)) (x : Arg T I K) :=
  Pulse.call (request c s H)
    (Platter.Concrete.routine_det (K:=K) c.terms c.pairs c.settings.axis c.valid c.width s H)
      x (∅,∅,0)

def ticks : Item T I K → ℕ
  | .scalar _ => 1
  | .plan => c.rig.plan.time
  | .form m X A z g => (Platter.Concrete.form c.settings m X A z g).time
  | .routine s H x => (dispatch c s H x).time

abbrev Path (T I K : Type) := List (Item T I K)

def units (l : Path T I K) : ℕ := (l.map (ticks c)).sum

def basic (e : List Steps.Event) : Path T I K := e.map .scalar

structure Run (T I K A : Type) where
  value : A
  path : Path T I K

def Exact (x : Run T I K A) (p : Pulse A) :=
  x.value = p.val ∧ units c x.path = p.time

end
end FastLDMI.Audit.DemandTrace
