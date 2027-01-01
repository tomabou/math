import FastLDMI.Execution.Rows.Permit
import FastLDMI.Global.Seek.Run
import FastLDMI.Global.Payout.Plan

/-! # Scripts use the entry size as the column in the register and bit tables -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Arbor Manual

variable {V W K : Type} [Fintype V] [DecidableEq V]
    {v : Axis V} {γ : ℕ} {d : Depot.Grid V W} {c : Vault.Settings V W}
    {b : Entry V W K} {E : Finset V} {T : Store V K} {S : Script V W K}

/-- Used by `Cot.archive`, `Lineup.trim` and `Passage.withdraw`. -/
theorem indexed (u : Payout.Indexed c b) : Serves c.v b.n := by
  rw [u.1]
  exact size_ok c.v _

variable [Field K] [DecidableEq K] [Fintype W] [DecidableEq W]

/-- `Seek.query` and `Seek.step` use the same address on two tables
of different element types. -/
theorem formed {Q : Input V K} (u : Seek.Form v γ d Q b) : Serves v b.n := by
  rw [u.size]
  exact size_ok v _

theorem script (u : Whole c.v c.γ c.d E T S) :
    ∀ a ∈ S, Serves c.v a.n := fun _ h => indexed (Payout.plans u _ h)

end
end FastLDMI.Global.Slate.Rows

