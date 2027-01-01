import FastLDMI.Audit.Carry.Stage
import FastLDMI.Audit.CallTree.Boundary

/-! # The reduction shell does not introduce a refinement call -/

namespace FastLDMI.Audit.Carry.Digits
open Scaling Scaling.DigitSteps Whole
set_option maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600

variable {X S : Type} {m : ℕ} {P : Routines X S m} {Q : S → Prop}

def Accepted (Q : S → Prop) : Whole.Event P → Prop
  | .reduction _ => True
  | .scaling b => Ready Q b

def Retained (Q : S → Prop) (l : Tape P) := ∀ c ∈ l, Accepted Q c

theorem Retained.append {u v : Tape P} (a : Retained Q u) (b : Retained Q v) :
    Retained Q (u ++ v) := by
  intro c e
  exact (List.mem_append.mp e).elim (a c) (b c)

theorem outside (l : List LDMI.Event) : Retained Q (shell P l) := by
  intro c h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  trivial

theorem between {l : Tape P} (a b : List LDMI.Event) (d : Retained Q l) :
    Retained Q (Whole.join a l b) :=
  ((((outside a).append (outside _)).append d).append (outside _)).append (outside b)

theorem inside {l : Log P} (d : Covers Q l) : Retained Q (inner l) := by
  intro c h
  obtain ⟨e,k,rfl⟩ := List.mem_map.mp h
  exact d e k

open LDMI Envelope Reduction Reduction.Physical
noncomputable section
variable {K : Type} [Field K] [DecidableEq K] {n x y : ℕ}
    {v : Backend n x y K}
    {q : CallTree.Reply v.m (labels n x y) v.state → Prop}

omit [DecidableEq K] in
theorem reserved (d : Supplies q (calls v)) :
    Law q (reservedScript v) (fun _ => True) (fun _ => True) :=
  (raw _).seq (main d)

theorem complete (d : Supplies q (calls v))
    {J : IntegerInput n x y K} {s : LDMI.Result n x y} {l : Tape (calls v)}
    (a : Whole.outer v J s l) : Retained q l := by
  obtain ⟨_,_,_,_,_,t,_,_,rfl⟩ := a
  apply between
  obtain ⟨_,t,rfl⟩ := t
  apply Retained.append
  · apply inside
    exact (embedded q _ _).append (by simp [Covers,Ready])
  obtain ⟨_,_,_,_,_,t,_,_,rfl⟩ := t
  apply between
  obtain ⟨_,u,rfl⟩ := t
  exact inside ((reserved d) trivial u).2

end
end FastLDMI.Audit.Carry.Digits
