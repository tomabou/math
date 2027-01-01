import FastLDMI.Execution.Rows.Query

/-! # Whole sweep of the finite mask at the exact time of the original pass -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Manual Arbor

variable {V W K : Type} [DecidableEq V] {v : Axis V} [Field K] [DecidableEq K]

def run (v : Axis V) (D : Finset V) (w : FinBook v K) (s : List (Ticket v W K)) := do
  let z ← create v false
  roll s ref z (step v D w)

theorem run_eq (v : Axis V) (D : Finset V) (w : Book V K)
    (s : List (Ticket v W K)) :
    Mirrors (limit v) (Seek.run v D w (s.map forget)) (run v D (limit v w) s) := by
  have g : Mirrors (limit v) (Slate.empty v false) (create v false) :=
    ⟨(create_exact v false).1.symm,(create_exact v false).2.symm⟩
  exact g.bind (fun a => sweep forget (limit v) (Seek.step v D w) (step v D (limit v w))
    (step_ok v D w) s a)

variable [Fintype V] [Fintype W] [DecidableEq W]

theorem run_whole {γ : ℕ} {d : Depot.Grid V W} {S : Script V W K}
    {E : Finset V} {T : Store V K} {Q : Input V K} {M : Matrix V V K}
    (g : Whole v γ d E T S) (r : Forest Q (Isle.inside E) T M)
    (D : Finset V) (w : Book V K) :
    ∃ s : List (Ticket v W K), s.map forget = S ∧
      (run v D (limit v w) s).val = limit v (Seek.out v D w S) ∧
      (run v D (limit v w) s).time = (Seek.run v D w S).time ∧
      (run v D (limit v w) s).time ≤ 510*(v.len+1)^2 := by
  obtain ⟨s,rfl⟩ := tickets (fun _ e => Seek.spec g r e)
  obtain ⟨h,t⟩ := run_eq v D w s
  rw [Seek.run_val] at h
  exact ⟨s,rfl,h.symm,t.symm,t.symm.le.trans (Seek.run_time g r)⟩

end
end FastLDMI.Global.Slate.Rows

