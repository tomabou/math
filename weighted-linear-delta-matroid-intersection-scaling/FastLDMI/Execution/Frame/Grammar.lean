import FastLDMI.Audit.CallTree.Ledger

/-! # Disjoint service calls and the cost of passing each argument -/

namespace FastLDMI.CallTree
open Global Numeric.Machine
noncomputable section
set_option maxHeartbeats 260000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500

/-- A partition into positive individual actions and service calls.
Each call owns the work of preparing its input, both control transfers
and a derivation for its actual argument. No rule supplies a price. -/
inductive Framed : List Piece → Prop where
  | empty : Framed []
  | single (e : Piece) (h : job e = none) (pos : 0 < e.ticks) : Framed [e]
  | service {A B : Type} (op : Scaling.Task A B) (q : Pulse A) (e : Paid op q.val)
      (fee : 4 ≤ q.time) :
      Framed [.calc q, .step .jump, .task op q.val e, .step .jump]
  | append {l r : List Piece} : Framed l → Framed r → Framed (l ++ r)

namespace Framed

theorem step (a : Steps.Event) : Framed [.step a] := .single _ rfl Nat.one_pos

theorem steps (l : List Steps.Event) : Framed (l.map Piece.step) := by
  induction l with
  | nil => exact .empty
  | cons e _ ih => exact (step e).append ih

theorem calculation {T} (p : Pulse T) (h : 0 < p.time) : Framed [.calc p] :=
  .single _ rfl h

theorem tally {l : List Piece} (f : Framed l) :
    2 * (jobs l).length ≤ (units l).length ∧
    (jobs l).length ≤ (pulses l).length ∧
    (pulses l).length + 3 * (jobs l).length ≤ paymentTotal l := by
  induction f with
  | empty => exact ⟨le_rfl,le_rfl,le_rfl⟩
  | single e d t =>
    cases e <;> simp [job,Piece.ticks,units,simple,pulses,payment,paymentTotal,jobs] at *
    omega
  | service op q e fee =>
    simp [units,simple,pulses,payment,paymentTotal,jobs,job]
    omega
  | append _ _ a b =>
    simp only [units,pulses,jobs,paymentTotal,List.filterMap_append,List.length_append,
      List.map_append,List.sum_append] at *
    omega

/-- Besides the cost of the jobs themselves, the bill covers at
least the length of the event list plus two per call. -/
theorem lower {l : List Piece} (f : Framed l) :
    l.length + 2 * (jobs l).length + jobTotal l ≤ duration l := by
  rw [ledger,partition]
  have h := f.tally.2.2
  omega

end Framed

end
end FastLDMI.CallTree

