import FastLDMI.Audit.Queue.Charge
import FastLDMI.Execution.Headers.Copy
import FastLDMI.TS2.Probe.Sensor

/-! # The concrete sensor given to the compressed matrix construction

The only sensor selected in the TS2 implementation is
`Probe.inside`'s `Probe.access`. It reads a cell at one of two addresses,
possibly followed by a negation, or emits zero. The tests use only the
two explicitly stored label vectors.
-/
namespace FastLDMI.Audit.Queue
open TS2 TS2.Clock
noncomputable section

namespace Sampling
open Scan.Machine.Code
variable {K V : Type} [Field K] [DecidableEq V] {m n a : ℕ}

open Physical Pulse.Consecutive

theorem scanned (p : Place a n m) (Y : Msg a K) :
    (Pulse.Consecutive.resume Y fun y =>
      observe (Pulse.fill (Strip.fin n) (Strip.fin m) (Probe.readAt p y.view))) =
      observe (Probe.scan p Y) := by
  rw [Pulse.Consecutive.resume_eq]
  rfl

theorem sensor (p : Place a n m) (π : Fin n → Fin m)
    (Y : Matrix (Fin n) (Fin m) K) (i j : Fin n) :
    let r := Probe.access p π Y i j
    (r.val,r.time) =
      if j = p.rim (π j) then (Y i (π j),21)
      else if i = p.rim (π i) then (-(Y j (π i)),38)
      else (0,29) := by
  simp only [Probe.access,Pulse.bind_val,Pulse.bind_time,Pulse.read,Pulse.equal,Pulse.test_val,
    Pulse.test_time,Pulse.fneg,Pulse.cell_val,Pulse.cell_time,decide_eq_true_eq,
    Pulse.ref_val,Pulse.ref_time]
  split_ifs <;> rfl

theorem concrete (p : Place a n m) (π : Fin n → Fin m) (Y : Matrix (Fin n) (Fin m) K)
    {l : ℕ} (e : Fin l → Fin n) (f : Fin n → K) (x : Fin n) (o : Bool) :
    let get := Probe.access p π Y
    let r := rows (Strip.fin n) e get f x o
    let v := Chip.sample (Strip.fin n) e get f x o
    (∀ i, (r.val i).extent = l+2 ∧ (r.val i).atSlot = v.val i) ∧
    r.time = v.time ∧ ∀ i j, (get i j).time ≤ 38 := by
  have q := rows_ok (Strip.fin n) e (Probe.access p π Y) f x o
  refine ⟨q.1,q.2,?_⟩
  intro i j
  have u := congrArg Prod.snd (sensor p π Y i j)
  dsimp only at u
  rw [u]
  split_ifs <;> norm_num

end Sampling

end
end FastLDMI.Audit.Queue
