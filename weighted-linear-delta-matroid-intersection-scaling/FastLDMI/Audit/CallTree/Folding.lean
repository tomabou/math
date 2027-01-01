import FastLDMI.Audit.CallTree.Invocation
import FastLDMI.Audit.Whole.Tape
import FastLDMI.Global.Concrete.Expose

/-! # Expanding the calls of any physical backend -/

namespace FastLDMI.CallTree
open Envelope Reduction Reduction.Physical Numeric.Entry
noncomputable section
set_option maxHeartbeats 250000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

variable {K : Type} [Field K] {n x y : ℕ} {v : Backend n x y K}


abbrev InputOf (v : Backend n x y K) := Source v.m (labels n x y) K v.state

abbrev Work (v : Backend n x y K) (s : InputOf v) :=
  Child v.storage v.engine v.height s

/-- Exactly the leaves or branches allowed at the common log boundary.
Digit outputs and times are supplied by the executable children. -/
inductive Expanded (v : Backend n x y K) where
  | reduction (e : LDMI.Event)
  | scaling (o : Scaling.DigitSteps.Op)
  | first (a : Input (labels n x y) K) (d : Work v (.first a))
  | next (a : NextInput v.m (labels n x y) K v.state) (d : Work v (.next a))

def collapse : Expanded v → Whole.Event (calls v)
  | .reduction e => .reduction e
  | .scaling o => .scaling (.unit o)
  | .first a d => .scaling (.first a d.reply d.time d.erase)
  | .next a d => .scaling (.next a d.reply d.time d.erase)

/-- Every valid call receipt, at any starting argument, is realizable
by at least one nested operational execution. -/
theorem onto (v : Backend n x y K) : Function.Surjective (collapse (v:=v)) := by
  intro e
  cases e with
  | reduction e => exact ⟨.reduction e,rfl⟩
  | scaling b =>
    cases b with
    | unit o => exact ⟨.scaling o,rfl⟩
    | first a y t p =>
      change invocation v.storage v.engine v.height (.first a) y t at p
      obtain ⟨d,rfl,rfl⟩ := invocation_iff.mp p
      exact ⟨.first a d,rfl⟩
    | next a y t p =>
      change invocation v.storage v.engine v.height (.next a) y t at p
      obtain ⟨d,rfl,rfl⟩ := invocation_iff.mp p
      exact ⟨.next a d,rfl⟩

def Rigid (v : Backend n x y K) :=
  v.storage.Determinate ∧ Numeric.Deterministic v.engine.op

theorem Rigid.fixed (r : Rigid v) : (calls v).Deterministic :=
  (r.1.functional r.2 v.height).deterministic

theorem Rigid.one (r : Rigid v) : Function.Injective (collapse (v:=v)) := by
  intro a b p
  cases a <;> cases b <;> simp only [collapse] at p <;> try (cases p <;> rfl)
  · obtain ⟨rfl,_⟩ := Scaling.DigitSteps.Block.first.inj (Whole.Event.scaling.inj p)
    congr 1
    exact Child.unique _ _ r.1 r.2
  · obtain ⟨rfl,_⟩ := Scaling.DigitSteps.Block.next.inj (Whole.Event.scaling.inj p)
    congr 1
    exact Child.unique _ _ r.1 r.2

end
end FastLDMI.CallTree
