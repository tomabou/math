import FastLDMI.Execution.Boundary.Parts

/-! # The local instruction accounting certificate for a full ordered log -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 380000

variable {A B K : Type} {m i : ℕ} [Field K] [DecidableEq K]
variable {p : Bank m i K}

variable {t : Stream m i K} {l : List Piece}

/-- The direct arithmetic and comparison charge, the nested methods and
the physical service executions are disjoint parts of the total. -/
structure Invoice (p : Bank m i K) (l : List Piece) (t : Stream m i K) : Prop where
  clock : total p t = duration l
  calls : t.filterMap call = jobs l
  external : t.filterMap basic = units l
  sum : duration l = (t.filterMap elementary).length + subtime p t + jobTotal l
  localResults : ∀ {A : Type} {q : Pulse A}, Piece.calc q ∈ l →
    ∃ x : Script p A, Expand p q x ∧ x.value = q.val ∧ elapsed p x.tape = q.time ∧
      ∃ a b, t = a ++ x.tape.map Op.instruction ++ b

theorem Replay.invoice (h : Replay p l t) : Invoice p l t := by
  refine ⟨h.exact,h.projections.1,h.projections.2,?_,fun e => h.segment e⟩
  rw [← h.exact,ledger p t,h.projections.1]
  rfl

structure Certified (p : Bank m i K) (l : List Piece) : Prop where
  complete : ∃ t, Replay p l t
  correct : ∀ t, Replay p l t → Invoice p l t

theorem certify (a : Recognized (Origin p) l) (b : ∀ e ∈ l, e.named (Service p))
    (w : List Steps.Event) :
    Certified p (w.map Piece.step ++ l) := by
  refine ⟨?_,fun _ r => r.invoice⟩
  obtain ⟨t,h⟩ := replay a b
  induction w with
  | nil => exact ⟨_,h⟩
  | cons e w ih =>
    obtain ⟨s,u⟩ := ih
    exact ⟨_,Replay.cons (Block.unit (u:=.control e) rfl) u⟩

end
end FastLDMI.Boundary
