import FastLDMI.WindowSteps.Node

/-! Both services enter through a four-slot request, and project the live snapshot once. A nine-slot frame remains available to the caller for later updates. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}

abbrev Request (T I K W U : Type) := Global.Scene T I K W × (W → U)

structure Envelope (a : Axis W) (v : Axis (Axes T I)) (K U : Type) where
  sites : Handle a
  rows : Handle v
  bank : MM.Bank
  data : Request T I K W U

structure Args (a : Axis W) (v : Axis (Axes T I)) (K U : Type) where
  sites : Handle a
  rows : Handle v
  bank : MM.Bank
  tree : Numeric.Tree T W
  grid : MatrixD (Axes T I) W
  table : Store (Axes T I) K
  active : Finset T
  chosen : Finset W
  values : W → U

variable {a : Axis W} {v : Axis (Axes T I)}

def submit (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Request T I K W U) : Trace (Envelope a v K U) := do
  allocate
  let i ← move (axis a)
  let j ← move (axis v)
  let b ← move β
  let q ← move x
  let e ← put (Envelope.mk i j b q)
  jump
  pure e

def unpack (e : Envelope a v K U) : Trace (Args a v K U) := do
  let x ← read e.data
  let c ← read x.1
  let y ← read c.live
  let f ← read y.snap
  allocate
  let i ← move e.sites
  let j ← move e.rows
  let β ← move e.bank
  let h ← move c.tree
  let g ← move c.grid
  let w ← move f.tree
  let s ← move y.active
  let r ← move c.chosen
  let q ← move x.2
  pure ⟨i,j,β,h,g,w,s,r,q⟩

def setup (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Request T I K W U) : Trace (Args a v K U) := do
  let e ← submit a v β x
  unpack e

theorem setup_eq (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Request T I K W U) :
    (setup a v β x).value = ⟨axis a,axis v,β,x.1.tree,x.1.grid,x.1.live.snap.tree,
      x.1.live.active,x.1.chosen,x.2⟩ ∧ (setup a v β x).cost = 34 := by
  simp only [setup,submit,unpack,bind_value,bind_cost,move_value,move_cost,read_value,
    read_cost,put_value,put_cost,allocate_cost,jump_cost,pure_value,pure_cost,and_self]

def forward (e : Args a v K U) : Trace (Args a v K U) := do
  let i ← pass e.sites
  let j ← pass e.rows
  let b ← pass e.bank
  let h ← pass e.tree
  let g ← pass e.grid
  let w ← pass e.table
  let s ← pass e.active
  let r ← pass e.chosen
  let q ← pass e.values
  pure ⟨i,j,b,h,g,w,s,r,q⟩

theorem forward_eq (e : Args a v K U) :
    (forward e).value = e ∧ (forward e).cost = 27 := by
  simp only [forward,bind_value,bind_cost,pass_value,pass_cost,pure_value,pure_cost,and_self]

end
end FastLDMI.WindowSteps

/-! A single dispatch of estimate. The original caller also pays the one entry tick of Pulse.invoke. -/

namespace FastLDMI.WindowSteps
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open scoped Matrix
noncomputable section

variable {V U T I K W : Type}
variable [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K] [DecidableEq K]

def quote (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) : Trace (W → ℕ) := do
  let e ← setup a v β x
  let f ← forward e
  call (.estimate f.sites.get f.rows.get f.bank f.tree f.grid f.table f.active
    f.chosen f.values)

theorem quote_eq (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) :
    measured (quote a v β x) = Ship.quote a v β x := by
  apply measured_eq
  · simp only [quote,Ship.quote,bind_value,(setup_eq ..).1,(forward_eq ..).1,
      call_value,Call.run,Handle.get]
  simp only [quote,Ship.quote,bind_cost,(setup_eq ..).1,(setup_eq ..).2,(forward_eq ..).1,
    (forward_eq ..).2,call_cost,Call.run,Handle.get]
  change _ = _ + 64
  omega

def invoke {A : Type} (p : Trace A) : Trace A := do
  jump
  p

theorem invoke_eq {A : Type} (p : Trace A) :
    (Pulse.invoke (measured p)).val = (invoke p).value ∧
      (Pulse.invoke (measured p)).time = (invoke p).cost := by
  rw [invoke,bind_cost]
  exact ⟨rfl,rfl⟩

theorem individual_iff (a : Axis W) (v : Axis (Axes T I)) (β : MM.Bank)
    (x : Ruler.Input T I K W) (y : W → ℕ) (t : ℕ) :
    Ship.individual a v β x y t ↔
      (invoke (quote a v β x)).value = y ∧ (invoke (quote a v β x)).cost = t := by
  rw [Ship.individual,Stations.task,← quote_eq,(invoke_eq ..).1,(invoke_eq ..).2]

end
end FastLDMI.WindowSteps
