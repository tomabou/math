import FastLDMI.Execution.Stored.Attempt
import FastLDMI.Execution.Stored.Holds

/-! # The response and the next iteration share the cache returned by the handler -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}
open Global.Cache Roster
variable [DecidableEq T] [DecidableEq I]
local notation "Ix" => Axes T I
local notation "Ax" => Cache.Aux T I n

open Listing.Demand
variable {P : Cargo T I K → Prop} {Q : Rig.Exposed T I K → Prop}
    {l : Listing.Script (StepArg T I K)} {g : ℕ}

abbrev Protocol (T I K : Type) :=
  Session (Packet T I K) (Rig.Request T I K) (Rig.Exposed T I K) (Marked.Answer T I)

structure Keeps (P : Cargo T I K → Prop) (Q : Rig.Exposed T I K → Prop)
    (w : Protocol T I K) : Prop where
  ask : ∀ x t, P x.2.2 → P (w.ask x t).val.2.1
  prepare : ∀ u v, P u.2.1 → (w.route.prepare u).val = some v → Q v
  reply : ∀ x a, P x.2.2 → P (w.respond x a).val.1.2.2

theorem inner_safe {u : Rig.Request T I K} {v : Rig.Exposed T I K}
    (a : P u.2.1) (b : Q v) : Holds (SafeStep P Q) (inner u v) :=
  (((((Holds.argument (F:=SafeStep P Q) (u:=.prepare u) a).next .aux).next (Holds.argument (F:=SafeStep P Q) (u:=.ref v) b)).next .aux).next
      (Holds.argument (F:=SafeStep P Q) (u:=.solve v) b)).next .aux

variable {w : Protocol T I K} {x y : Packet T I K} {t : ℕ × ℕ}

theorem Keeps.response (s : Keeps P Q w) (e : Answered w (x,t) (y,g) l)
    (h : P x.2.2) : P y.2.2 ∧ Holds (SafeStep P Q) l := by
  obtain ⟨v,d,b,i⟩ := e
  have u := s.ask x t h
  have r := s.prepare _ _ u d
  refine ⟨?_,?_⟩
  · have f := s.reply x (w.route.search v).val h
    rw [← b] at f
    exact f
  · rw [i]
    exact ((((Holds.argument (F:=SafeStep P Q) (u:=.ask x t) h).next .aux).next (inner_safe u r)).next .aux).next
      (Holds.argument (F:=SafeStep P Q) (u:=.reply x (w.route.search v).val) h)

end
end FastLDMI.Saved
