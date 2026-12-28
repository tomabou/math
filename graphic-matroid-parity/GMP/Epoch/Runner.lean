import GMP.Near.Engine

/-!
# A single orientation and its external ports

The stored type and the active type may differ. For each representation
the program that computes the launch parameters is fixed in advance.
-/

namespace GMP.Epoch

open GMP.Queries.Digit GMP.Cost GMP.Near.Engine
open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Pure (Values)
open GMP.Near.Short (Menu)
open GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

variable {E : Type} {c d k j : ℕ} {f b : Bool}

structure Runner (E : Type) where
  D : Type
  T : Type
  H : Type
  p : Near.Engine.Machine E D T H
  plan : Header → Run D
  checked : Checked Bit plan
  rates : Rates
  C : ℕ
  A : ℕ
  degree : ℕ

namespace Runner

variable (a : Runner E)

abbrev Ice := Near.Engine.Frozen (a.p.method 4) a.T
abbrev Fire := Near.Engine.Live (a.p.method 4) a.H
abbrev File := Frame E a.T a.H

def start : Near.Engine.Input 4 E → Run (a.Ice × E) :=
  Near.Engine.start a.p a.plan

def stop : a.Fire × E → Run (a.Ice × E) :=
  endEpoch (a.p.method 4) a.p.lists

def run : (ℕ × ℕ) × a.Ice × E → Run (a.Fire × E) :=
  beginEpoch (a.p.method 4) a.p.lists a.p.ports

def find : Prompt 4 × a.Fire × E → Run ((a.Fire × E) × ℕ) :=
  probe (a.p.method 4) a.p.lists a.p.ports

theorem start_checked : Checked Bit a.start := checkedStart a.p _ a.checked
theorem stop_checked : Checked Bit a.stop := checkedEnd _ _
theorem run_checked : Checked Bit a.run := checkedBegin _ _ _
theorem find_checked : Checked Bit a.find := checkedProbe _ _ _

def amount (x : Batch 4) := x.allowance a.A a.degree

structure Correct (a : Runner E) (ports : Ports E) (f tiny : Bool) (c d : ℕ) : Prop where
  side : a.p.f = f
  straight : a.p.rev = false
  port : a.p.ports = ports
  bound : a.C = c
  pos : 0 < a.A
  launch : ∀ {x : Batch 4} {S : Snapshot E} {e : E}, Fits x c d → x.tiny = tiny → S.valid e →
    Launched a.p a.rates x a.C (a.amount x) S e (a.start (x.input e))

theorem supply (ports : Ports E) (f tiny : Bool) (c d : ℕ) :
    ∃ a : Runner E, a.Correct ports f tiny c d := by
  obtain ⟨h,A,r,bounds⟩ := Near.Engine.bounds ports f false 4 c d
  cases tiny
  · exact ⟨⟨_,_,_,large ports f false,longPlan 4 f,checkedLongPlan ..,h,c,A,r⟩,
      rfl,rfl,rfl,rfl,bounds.positive,fun fits tiny ok => bounds.long fits tiny ok⟩
  exact ⟨⟨_,_,_,small ports f false c,shortPlan 4 f,checkedShortPlan ..,h,c,A,r⟩,
      rfl,rfl,rfl,rfl,bounds.positive,fun fits tiny ok => bounds.short fits tiny ok⟩

end Runner

structure Duo (E : Type) where
  l : Runner E
  r : Runner E

namespace Duo

variable (a : Duo E)

abbrev Ready := (a.l.Ice × a.r.Ice) × E
abbrev Active := (a.l.Fire × a.r.Fire) × E

end Duo

end GMP.Epoch
