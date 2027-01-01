import FastLDMI.Execution.Locals.Transfer
import FastLDMI.Execution.Boundary.Replay

/-! # One closed local program, service call or primitive per outer instruction -/

open LDMI
namespace FastLDMI.Locals
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry Boundary
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3600
set_option maxHeartbeats 320000

variable {Γ Δ E A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
local notation "TreeStore" => Arbor.Store V K
local notation "Snap" => Install.Snapshot T I K
local notation "SceneT" => Scene T I K W
variable {p : Bank m i K}

variable [Field K] [DecidableEq K]
variable {e : Piece} {v : Stream m i K}

inductive Frame (p : Bank m i K) : Piece → Stream m i K → Prop
  | simpleStep {e u} (h : simple e = some u) : Frame p e [.basic u]
  | step {A Γ : Type} {q : Pulse A} {f : Plan m i K Γ A}
      {x : Γ} {y : A} {l : Tape m i K} (d : Stored p q x f) (t : f.Exec p x y l) :
      Frame p (.calc q) (l.map Op.instruction)
  | service {U F : Type} {op : Scaling.Task U F} {x : U} (ok : Service p op)
      (d : Paid op x) : Frame p (.task op x d) [.service ⟨U,F,op,x,d⟩]

theorem frame_iff : Frame p e v ↔ Block p e v := by
  constructor
  · intro h
    cases h with
    | simpleStep u => exact .unit u
    | step d t =>
      obtain ⟨_,rfl⟩ := (Plan.exact _ _ _ _ _).mp t
      exact .localRun d.expand
    | service a d => exact .service a d
  · intro h
    cases h with
    | unit u => exact .simpleStep u
    | @localRun A q s d =>
      obtain ⟨Γ,x,f,c,rfl⟩ := installed d
      exact .step c ((f.exact p x _ _).mpr ⟨rfl,rfl⟩)
    | service a d => exact .service a d

theorem Frame.clock (h : Frame p e v) : Boundary.total p v = e.ticks :=
  (frame_iff.mp h).exact

end
end FastLDMI.Locals
