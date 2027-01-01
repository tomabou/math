import FastLDMI.Numeric.Entry.Correspondence
import FastLDMI.Numeric.Entry.Code.Carry
import FastLDMI.Numeric.Entry.Code.Sign
import FastLDMI.Numeric.Scaling

/-!
# Connecting charged entry materialization to the numerical driver

Only three storage operations remain. Mount starts a physical store on
a fresh, explicit matrix. At release one can read the mask of the origin
and the effective contact and coefficient tables of the finished forest.
Each operation is a single execution graph with both output and time.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric.Entry

open Code Scaling Dispatch

abbrev Seed (m i : ℕ) (K : Type) := Initial (Fin (width m i)) (Fin m) (Fin i) K
abbrev Input (i : ℕ) (K : Type) := Code.First.Input i K
abbrev ChartNode (m i : ℕ) (X : Type) := Node (width m i) m X
abbrev ChartEngine (m i : ℕ) (K X : Type) := Engine (width m i) m (Fin i) K X
abbrev NextInput (m i : ℕ) (K X : Type) := Input i K × Answer i (ChartNode m i X)

structure StorageOps (m i : ℕ) (K X : Type) where
  mount : Task (Arg (Seed m i K) i) X
  forest : Task X (Canopy (Fin m) (Fin i) K)
  read : Task X (Fin i → Bool)

namespace StorageOps

variable {X K : Type} {m i : ℕ} [Field K] (C : StorageOps m i K X)

def refineInput (x : NextInput m i K X) (P : Canopy (Fin m) (Fin i) K) :
    Carry.Input m i K := (P,x.2.1,x.1.2.2)

/-- The sign entry gets one input reference, writes the materialized
reference, reads the fee bundle, forms the mount argument and stores
the resulting tree and state references. -/
def mountClock (build install : ℕ) :=
  (Clock.fields 4 5 0).basic + build + install

/-- In addition to the mount sequence, read the preceding state,
the input bundle, the previous mask, the fee array and the two results
of the projections. Write the new input triple and the forest result. -/
def carryClock (release build install : ℕ) :=
  (Clock.fields 7 5 0).basic + release + mountClock build install

inductive FirstRun (h : 0 < m) : Task (Input i K) (ChartNode m i X) where
  | run {x : Input i K} {v t} (build : C.mount (Code.First.result h x,x.2) v t) :
      FirstRun h x ⟨(Code.First.result h x).tree,v⟩
        (mountClock ((Code.First.program K i h).time x) t)

inductive CarryRun : Task (NextInput m i K X) (ChartNode m i X) where
  | run {x : NextInput m i K X} {v p k t}
      (release : C.forest x.2.2.raw p k)
      (build : C.mount (Carry.result (refineInput x p),x.1.2) v t) :
      CarryRun x ⟨(Carry.result (refineInput x p)).tree,v⟩
        (carryClock k ((Carry.program K m i).time (refineInput x p)) t)

inductive ReadRun : Task (ChartNode m i X) (Fin i → Bool) where
  | run {x : ChartNode m i X} {bits t} (read : C.read x.raw bits t) :
      ReadRun x bits ((Clock.fields 1 1 0).basic+t)

def entries (h : 0 < m) : Entries (width m i) m i (Code.First.M i K) X :=
  ⟨C.FirstRun h,C.CarryRun,C.ReadRun⟩

structure Determinate : Prop where
  mount : Task.Deterministic C.mount
  forest : Task.Deterministic C.forest
  read : Task.Deterministic C.read

variable {C}

theorem Determinate.functional (det : C.Determinate)
    {E : ChartEngine m i K X} (d : Deterministic E.op) (h : 0 < m) :
    (C.entries h).Functional E := by
  refine ⟨?_,?_,?_,d⟩
  · intro x y z a b s t
    cases s with
    | run p =>
      cases t with
      | run q =>
        obtain ⟨rfl,rfl⟩ := det.mount p q
        exact ⟨rfl,rfl⟩
  · intro x y z a b s t
    cases s with
    | run p u =>
      cases t with
      | run q v =>
        obtain ⟨rfl,rfl⟩ := det.forest p q
        obtain ⟨rfl,rfl⟩ := det.mount u v
        exact ⟨rfl,rfl⟩
  · intro x y z a b s t
    cases s with
    | run p =>
      cases t with
      | run q =>
        obtain ⟨rfl,rfl⟩ := det.read p q
        exact ⟨rfl,rfl⟩

end StorageOps
end FastLDMI.Numeric.Entry
