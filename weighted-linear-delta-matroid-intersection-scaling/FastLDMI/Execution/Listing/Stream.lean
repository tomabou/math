import FastLDMI.Execution.Listing.Emit
import FastLDMI.Execution.Subcall.Realize

/-! # Composing all the service blocks of one complete execution -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Listing
open Subcalls Scaling Global Numeric Numeric.Machine Numeric.Dynamic
noncomputable section

set_option maxHeartbeats 300000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500
variable {A B C U V X Y Z K T I : Type} {i m n r N u : ℕ}

variable [Field K] [DecidableEq K] {p : Bank m i K} {b : Book p}
  {j : CallTree.Job} {l : List Token} {t : Tape} {z : Label i}
  {e : Boundary.Op m i K} {v : Boundary.Stream m i K} {q : ProgramList b}
  {w : List CallTree.Piece}

inductive Stream (b : Book p) : Boundary.Stream m i K → ProgramList b → Prop
  | nil : Stream b [] []
  | cons {e s u v} (a : Step b e u) (d : Stream b s v) : Stream b (e::s) (u ++ v)

theorem Stream.display (h : Stream b v q) : Subcalls.Display b v (lower q) := by
  induction h with
  | nil => exact .nil
  | cons a _ ih =>
    rw [lower_append]
    exact .cons a.project ih

theorem recover (h : Subcalls.Display b v l) :
    ∃ q, Stream b v q ∧ lower q = l := by
  induction h with
  | nil => exact ⟨_,.nil,rfl⟩
  | cons a _ ih =>
    obtain ⟨r,d,e⟩ := step_exists a
    obtain ⟨q,f,g⟩ := ih
    exact ⟨_,.cons d f,by rw [lower_append,e,g]⟩

/-- Typed operands from one fixed installation, starting at setup and
ending with decoding. Computed clocks are absent from the listing. -/
def Executes (b : Book p) (w : List CallTree.Piece) (q : ProgramList b) : Prop :=
  ∃ v, Boundary.Replay p w v ∧ Stream b v q

theorem Executes.project (h : Executes b w q) : Subcalls.Realize b w (lower q) := by
  obtain ⟨v,d,g⟩ := h
  exact ⟨v,d,g.display⟩

theorem projection :
    Subcalls.Realize b w l ↔ ∃ q, Executes b w q ∧ lower q = l := by
  constructor
  · rintro ⟨v,d,g⟩
    obtain ⟨q,u,e⟩ := recover g
    exact ⟨q,⟨v,d,u⟩,e⟩
  · rintro ⟨q,h,rfl⟩
    exact h.project

theorem Executes.clock (h : Executes b w q) : CallTree.duration w = time q :=
  h.project.same_time.symm.trans (time_eq q).symm

end
end FastLDMI.Listing
