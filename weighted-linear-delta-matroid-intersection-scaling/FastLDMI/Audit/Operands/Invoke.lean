import FastLDMI.Audit.Operands.Tuning
import FastLDMI.TS2.Local.Body

/-! # Connecting the sheet view to the continuation

Neither reading the dimension nor taking the worker handle runs the
worker. The solve instruction after the input transfer pays its full
duration at the actual panel, including the oracle call and trimming.
-/

open LDMI
namespace FastLDMI.Audit.Operands.Tuning
open TS2 TS2.Rates TS2.Projection Global.Finder
noncomputable section

variable {V K A : Type} {N a m n l : ℕ}

def driver (d : Local.Desk K)
    (f : Local.Sheet K m → Select.Worker m K → Pulse A) := do
  let z ← d.tuning m
  let r := d.sheets m z
  let _ ← Pulse.ref m
  let _ ← Pulse.ref r.rig.T
  let u ← Pulse.ref r.worker
  f r u

theorem driver_exact (d : Local.Desk K)
    (f : Local.Sheet K m → Select.Worker m K → Pulse A) :
    let p := d.tuning m
    let v := d.sheets m p.val
    let q := f v v.worker
    (driver d f).val = q.val ∧ (driver d f).time = p.time + 1 + (6 + q.time) := by
  refine ⟨rfl,?_⟩
  simp only [driver,Pulse.bind_time,Pulse.ref_val,Pulse.ref_time]
  omega

theorem solve_exact (u : Select.Worker m K) (k : Fin m) (p : Panel (Fin m) K) :
    let q := u p.1 p.2.1 p.2.2.1 p.2.2.2 k
    (Local.solve u k p).val = q.val ∧ (Local.solve u k p).time = 18 + q.time := by
  refine ⟨rfl,?_⟩
  simp only [Local.solve,Pulse.bind_time,Pulse.fst,Pulse.snd]
  omega

variable [Field K] [DecidableEq K]

theorem charged (g : MM.Kernels) (N a : ℕ) (o : Service K)
    (f : Local.Sheet K m → Select.Worker m K → Pulse A) :
    let d := desk g N a o
    let p := Scalar.tune N m
    let v := view g a m o p.val
    let q := f v.value v.value.worker
    (driver d f).val = q.val ∧
    (driver d f).time = p.time + 1 + (v.events.length + q.time) :=
  driver_exact (desk g N a o) f

theorem worker (g : MM.Kernels) (a m : ℕ) (o : Service K) (z : ℕ × ℕ) :
    let d := strip g.menu m (rows m) z
    (view g a m o z).value.worker =
      Select.solve d g.wide (Strip.fin m) a (first m) (o m d) := rfl

variable [DecidableEq V]

theorem body_exact (o : Local.Desk K) (d : Axis V) (α : V ≃ Fin n)
    (s : Slots V) (x : V) (get : Chip.Read V K) (f : V → K) (w : V → ℕ)
    (e : Fin m → V) (ρ : Fin l → V) (mix : Fin n → Fin l → K) (π : V → Fin m) :
    Local.body o d α s x get f w e ρ mix π =
      driver o (m:=m) (fun r u => do
        let b ← Local.inputR r.rig.d e π s get f w
        let k ← Pulse.read π x
        let y ← Local.solve u k b
        Sparse.complete d r.rig o.bank α s x e ρ π mix k y b) :=
  rfl

end
end FastLDMI.Audit.Operands.Tuning
