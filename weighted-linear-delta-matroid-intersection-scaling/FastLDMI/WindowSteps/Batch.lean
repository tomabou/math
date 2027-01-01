import FastLDMI.WindowSteps.Dispatch
import FastLDMI.WindowSteps.Service

/-! Packet preparation precedes all updates. The update follows the axis and uses the packet array just constructed. The distance sweep reads the original tree and distance table. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K] [DecidableEq K]
variable {a : Axis W} {v : Axis (Axes T I)}

def book (e : Args a v K ℕ) : Trace (W → Option (Ship.Packet (Axes T I) K)) := do
  let f ← forward e
  call (.book f.sites.get f.rows.get f.bank f.tree f.grid f.table f.active f.chosen f.values)

def sequence (e : Args a v K ℕ) (r : W → Option (Ship.Packet (Axes T I) K)) :
    Trace (Store (Axes T I) K) := do
  let l ← read e.sites.get.indices
  let i ← move e.rows
  let x ← move e.table
  let F ← move e.chosen
  let b ← move r
  let t ← move l
  call (.sequence i.get x F b t)

def sweep (e : Args a v K ℕ) (seed : T) : Trace (MatrixD (Axes T I) W) := do
  let i ← move e.sites
  let j ← move e.rows
  let B ← pass e.tree
  let q ← pass seed
  let s ← pass e.values
  let g ← pass e.grid
  call (.doubled i.get j.get B q s g)

def finish (x : Store (Axes T I) K) (d : MatrixD (Axes T I) W) :
    Trace (Global.Moved T I K W) := do
  allocate
  let y ← put x
  let g ← put d
  pure (y,g)

def perform (a : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Request T I K W ℕ) : Trace (Global.Moved T I K W) := do
  let e ← setup a v β x
  let b ← book e
  let r ← sequence e b
  let d ← sweep e seed
  finish r d

theorem perform_eq (a : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Request T I K W ℕ) :
    measured (perform a v seed β x) = Convoy.perform a v seed β x := by
  apply measured_eq
  · simp only [perform,Convoy.perform,book,sequence,sweep,finish,bind_value,pure_value,
      (setup_eq ..).1,(forward_eq ..).1,read_value,put_value,move_value,pass_value,
      call_value,Call.run,Handle.get]
  simp only [perform,Convoy.perform,book,sequence,sweep,finish,bind_cost,bind_value,
    (setup_eq ..).1,(setup_eq ..).2,(forward_eq ..).1,(forward_eq ..).2,
    read_cost,read_value,put_cost,pure_cost,move_cost,move_value,pass_cost,pass_value,
    allocate_cost,call_cost,call_value,Call.run,Handle.get]
  change _ = _ + 100
  omega

theorem advance_iff (a : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Request T I K W ℕ) (y : Global.Moved T I K W) (t : ℕ) :
    Convoy.advance a v seed β x y t ↔
      (invoke (perform a v seed β x)).value = y ∧ (invoke (perform a v seed β x)).cost = t := by
  rw [Convoy.advance,Stations.task,← perform_eq,(invoke_eq ..).1,(invoke_eq ..).2]

end
end FastLDMI.WindowSteps

/-! The book uses the original snapshot. Its actual packet table feeds the ensuing update, followed by the separate distance sweep. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K] [DecidableEq K]
variable {a : Axis W} {v : Axis (Axes T I)}

omit [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K] [DecidableEq K] in
theorem setup_calls (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Request T I K W U) : calls (setup a v β x) = [] := by
  simp only [setup,submit,unpack,calls_bind,calls_move,calls_read,calls_put,
    calls_allocate,calls_jump,calls_pure,List.nil_append]

omit [DecidableEq T] [DecidableEq I] [DecidableEq W] [Field K] [DecidableEq K] in
theorem forward_calls (e : Args a v K U) : calls (forward e) = [] := by
  simp only [forward,calls_bind,calls_pass,calls_pure,List.nil_append]

theorem quote_calls (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) :
    calls (quote a v β x) = [.sub (.estimate a v β x.1.tree x.1.grid x.1.live.snap.tree
      x.1.live.active x.1.chosen x.2)] := by
  simp only [quote,calls_bind,calls_one,setup_calls,forward_calls,(setup_eq ..).1,
    (forward_eq ..).1,List.nil_append,Handle.get]

theorem perform_calls (a : Axis W) (v : Axis (Axes T I)) (seed : T) (β : MM.Bank)
    (x : Request T I K W ℕ) :
    let c := x.1
    let prep : Call _ := .book a v β c.tree c.grid c.live.snap.tree c.live.active c.chosen x.2
    calls (perform a v seed β x) =
      [.sub prep,.sub (.sequence v c.live.snap.tree c.chosen prep.run.value a.indices),
        .sub (.doubled a v c.tree seed x.2 c.grid)] := by
  simp only [perform,book,sequence,sweep,finish,calls_bind,calls_move,calls_read,calls_put,
    calls_allocate,calls_pass,calls_pure,calls_one,setup_calls,forward_calls,
    bind_value,call_value,read_value,move_value,pass_value,(setup_eq ..).1,(forward_eq ..).1,
    Handle.get,List.nil_append,List.append_nil,List.cons_append]

end
end FastLDMI.WindowSteps
