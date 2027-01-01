import FastLDMI.Audit.CallTree.Itemized
import FastLDMI.Execution.Projection

/-! # Refining the setup-inclusive execution record on every argument

Transport across equality of installed pages preserves the ordered log.
Expansion replaces each digit receipt by its nested computation, preserving
both its clock and the complete operational record after erasure.
-/

open LDMI
namespace FastLDMI.Operational
open Global Steps Envelope Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 160000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
variable {P : Program} {test : ZeroOracle z} {J : IntegerInput n x y K}
    {s : LDMI.Result n x y} {l : Record P test n x y}
    {r : P.Transcript test n x y}

def reload {a b : Backend n x y K} (h : a = b) (t : Whole.Tape (calls a)) :
    Whole.Tape (calls b) := h ▸ t

theorem reload_ticks {a b : Backend n x y K} (h : a = b) (t : Whole.Tape (calls a)) :
    Whole.ticks (reload h t) = Whole.ticks t := by subst b; rfl

theorem reload_outer [DecidableEq K] {a b : Backend n x y K} (h : a = b)
    {t : Whole.Tape (calls a)} (e : Whole.outer a J s t) :
    Whole.outer b J s (reload h t) := by subst b; exact e

theorem installed_eq (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    (install P K n x y).pages = P.pages K n x y := by
  change numberPages P K n x y = _
  rw [numberPages_eq]

def unpack (l : Record P test n x y) : P.Trace test n x y :=
  letI := test.equality
  reload (installed_eq P K n x y) l.tape

theorem unpack_body (a : run P test J s l) :
    P.body test J s (unpack l) := by
  letI := test.equality
  exact reload_outer (installed_eq P K n x y) a.2

/-- Each setup event becomes one entry in the action transcript.
All remaining entries come from the expanded physical run. -/
def stream (l : Record P test n x y) (r : P.Transcript test n x y) :=
  l.setup.map CallTree.Piece.step ++ r.events

theorem stream_cost (d : P.Stable) (e : P.executes test J s r)
    (a : CallTree.forget r.calls = unpack l) :
    l.cost = CallTree.duration (stream l r) := by
  letI := test.equality
  have t := CallTree.Handler.counts (d.safe (K:=K)) r.calls e.2
  rw [stream,CallTree.duration_append,CallTree.duration_steps,t,a,unpack,reload_ticks]
  rfl

theorem clock_eq (d : P.Stable) (h : run P test J s l)
    (e : P.executes test J s r) (a : CallTree.forget r.calls = unpack l) :
    l.cost = r.clock := by
  rw [stream_cost d e a,stream,CallTree.duration_append,CallTree.duration_steps,h.1]
  letI := test.equality
  exact congrArg (fun z => z + CallTree.duration r.events)
    (enterProgram_exact P.degree n x y).2

/-- No validity hypothesis on the original input is needed. Erasure
recovers the exact tape, including every call argument and return value. -/
structure Detailed (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : Record P test n x y) (r : P.Transcript test n x y) : Prop where
  base : run P test J s l
  executes : P.executes test J s r
  same : CallTree.forget r.calls = unpack l
  itemized : r.Itemized
  events : l.cost = CallTree.duration (stream l r)
  paid : l.cost = r.clock

theorem detailed (d : P.Stable) (u : P.Rigid) (h : run P test J s l) :
    ∃! r, Detailed P test J s l r := by
  letI := test.equality
  obtain ⟨f,t⟩ := CallTree.expand (unpack l)
  have a : P.routed test J s f := by
    rw [Program.routed,t]
    exact unpack_body h
  obtain ⟨i,g,_⟩ := CallTree.Handler.plays (P.installs K n x y) f
  let r : P.Transcript test n x y := ⟨f,i⟩
  have e : P.executes test J s r := ⟨a,g⟩
  exact ⟨r,⟨h,e,t,Program.itemized e,stream_cost d e t,clock_eq d h e t⟩,
    fun _ b => (Program.executes_single d u b.executes e).2⟩

/-- Erase a detailed log to the operational record, preserving all
the tape entries rather than just the output and clock. -/
def erase (r : P.Transcript test n x y) : Record P test n x y :=
  letI := test.equality
  ⟨(install P K n x y).events,
    reload (installed_eq P K n x y).symm (CallTree.forget r.calls)⟩

theorem reload_reverse {a b : Backend n x y K} (h : a = b)
    (t : Whole.Tape (calls b)) : reload h (reload h.symm t) = t := by
  subst b
  rfl

theorem erase_tape (r : P.Transcript test n x y) :
    unpack (erase r) = CallTree.forget r.calls := by
  letI := test.equality
  unfold unpack erase
  dsimp only
  exact reload_reverse (installed_eq P K n x y) (CallTree.forget r.calls)

theorem erase_run (e : P.executes test J s r) : run P test J s (erase r) := by
  letI := test.equality
  unfold run erase
  dsimp only
  exact ⟨rfl,reload_outer (J:=J) (s:=s) (t:=CallTree.forget r.calls)
    (installed_eq P K n x y).symm e.1⟩

theorem Detailed.erased (a : Detailed P test J s l r) : erase r = l := by
  letI := test.equality
  have g := a.base.1
  have t := a.same
  cases l with
  | mk u v =>
    rw [erase,Transcript.mk.injEq]
    refine ⟨g.symm,?_⟩
    rw [t]
    exact reload_reverse (installed_eq P K n x y).symm v

/-- This operational criterion tests neither a duration nor an invoice. -/
theorem detailed_iff (d : P.Stable) :
    Detailed P test J s l r ↔ P.executes test J s r ∧ erase r = l := by
  constructor
  · intro q
    exact ⟨q.executes,q.erased⟩
  · rintro ⟨e,rfl⟩
    have t := (erase_tape r).symm
    have b := erase_run e
    exact ⟨b,e,t,Program.itemized e,stream_cost d e t,clock_eq d b e t⟩

theorem run_iff_detailed (d : P.Stable) (u : P.Rigid) :
    run P test J s l ↔ ∃! r, Detailed P test J s l r :=
  ⟨detailed d u,by rintro ⟨_,a,_⟩;exact a.base⟩

open Blocking.Tree.BandInput.Swift (Reader)

theorem compiled_detailed {ω : Reader} {p : TS2.Plant.Code} {v : p.Valid}
    (a : Concrete.Settings ω p v) {l : Record (Concrete.compiled a) test n x y}
    (h : run (Concrete.compiled a) test J s l) :
    ∃! r, Detailed (Concrete.compiled a) test J s l r :=
  detailed (Concrete.compiled_stable a) (Concrete.compiled_rigid a) h

end
end FastLDMI.Operational
