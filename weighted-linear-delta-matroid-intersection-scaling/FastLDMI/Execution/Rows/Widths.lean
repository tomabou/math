import FastLDMI.Execution.Rows.Permit
import FastLDMI.Global.Slate.Packet

/-! # The numbers of children and the width of a plan fit the allocated rows -/

open LDMI
namespace FastLDMI.Global.Slate.Rows
open Pulse
noncomputable section

open Arbor
variable {V W K : Type} [Fintype V] [DecidableEq V] {v : Axis V}
    {γ : ℕ} {d : Depot.Grid V W} {C : Finset V}
    {h : V} {x : Bed V K} {φ : V → K} {L : ℤ} {p : Plan V W K}

/-- Sizes originating from a pass over the axis, including the
`Cache.readout` case, can index a row at every vertex. -/
theorem numbered (v : Axis V) (m : V → V) {l : List V} (u : l.Nodup) (i : V) :
    Serves v ((number v l m).val i) := by
  rw [number_val v u]
  exact size_ok v _

theorem readout (v : Axis V) (m : V → V) (i : V) :
    Serves v ((number v v.indices m).val i) :=
  numbered v m v.nodup i

/-- The column written by `insertGift` and all columns read by
`atHead` in `emitAt` or `Seek.done`. -/
theorem prepared (u : Prepared v γ d C h x φ L p) :
    Serves v p.n ∧ ∀ i, Serves v (p.sizes i) := by
  rw [u.amount,u.choices]
  exact ⟨size_ok v C,fun i => size_ok v _⟩

end
end FastLDMI.Global.Slate.Rows

