import FastLDMI.ClosedCapsule.Source
import FastLDMI.ClosedCapsule.Interpreter

/-! Both epoch branches retain the same three fields. The stored group and rate arrays are those available when settling the cab. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}

def packRates (z : Tape V K) (m : V → V) (f : V → K) : Steps.Evaluation (Middle V K) :=
  ⟨⟨z,m,f⟩,[.load,.load,.load,.allocate,.store,.store,.store]⟩

def finish (v : Axis V) (β : MM.Bank) (h : 0 < b) (τ : Carry.Ledger V K) (m : V → V) :
    MM.Result (Matrix V V K × Middle V K) :=
  let y := discharge true v β h τ.s
  let u := Carry.material v (Carry.pending m τ.f) y.value.1
  let r := packRates y.value.2 m τ.f
  ⟨(u.val,r.value),y.cost+u.time+(23+r.events.length)⟩

theorem finish_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (τ : Carry.Ledger V K) (m : V → V) :
    interpret (fun p => (p.1,middle v β h p.2)) (finish v β h τ m) = Carry.finish v β h τ m :=
  rfl

def settle (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Ride.Cab V K) :
    MM.Result (Store V K × Middle V K) :=
  let y := finish v β h a.ledger a.top.m
  let z := Layering.Tables.external v a.top.m y.value.1
  ⟨(a.top.atB z.val,y.value.2),y.cost+z.time+30⟩

theorem settle_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (a : Ride.Cab V K) :
    interpret (fun p => (p.1,middle v β h p.2)) (settle v β h a) = Ride.settle v β h a :=
  rfl

end
end FastLDMI.ClosedCapsule

/-! These two paths use the original drive and tripper. Each stores the output of settle at the point where its trace becomes available. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}
variable [DecidableEq K]

abbrev Partial (V K : Type) := ℤ × Store V K × Middle V K
abbrev Output (V K : Type) := ℤ × Store V K × Program V K

def link (v : Axis V) (β : MM.Bank) (h : 0 < b) (p : Partial V K) : Epoch.Output V K :=
  (p.1,p.2.1,middle v β h p.2.2)

def output (v : Axis V) (β : MM.Bank) (h : 0 < b) (p : Output V K) : Epoch.Output V K :=
  (p.1,p.2.1,denote v β h p.2.2)

abbrev SmallRun (V K : Type) := ℕ × Store V K × Middle V K

def extend (r : SmallRun V K) : Partial V K := (r.1,r.2)

def shortRun (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K)
    (X : Matrix V V K) (order : List V) : MM.Result (SmallRun V K) :=
  let o := Reporter.number (DTree.Index.ofAxis u₀) v.len order
  let y := Ride.boot v u₀ t x X
  let z := Ride.drive v u₀ β h mate o.value t d c y.value
  let a := settle v β h z.value.2
  ⟨(z.value.1,a.value),o.cost+y.cost+z.cost+a.cost+50⟩

theorem shortRun_eq (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (t : Finset V) (c : ℤ) (d : ℕ) (x : Store V K)
    (X : Matrix V V K) (order : List V) :
    interpret (link v β h ∘ extend) (shortRun v u₀ β h mate t c d x X order) =
      interpret Epoch.extend (Ride.ride v u₀ β h mate t c d x X order) := rfl

def longRun (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (t : Finset V) (c u : ℤ) (x : Store V K)
    (X : Matrix V V K) (order : List V) : MM.Result (Partial V K) :=
  let o := Reporter.number (DTree.Index.ofAxis u₀) v.len order
  let y := Ride.boot v u₀ t x X
  let z := Epoch.tripper v u₀ β h mate o.value t c u (Epoch.depth v.len) 0 y.value
  let a := settle v β h z.value.2
  ⟨(z.value.1,a.value),o.cost+y.cost+z.cost+a.cost+60⟩

theorem longRun_eq (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (t : Finset V) (c u : ℤ) (x : Store V K)
    (X : Matrix V V K) (order : List V) :
    interpret (link v β h) (longRun v u₀ β h mate t c u x X order) =
      Epoch.cross v u₀ β h mate t c u x X order := rfl

end
end FastLDMI.ClosedCapsule

/-! Closing combines exactly the two orientation descriptors with the matching middle descriptor. Each is written by reference. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}
variable [DecidableEq K]

def assemble (u : Orient V K) (t : Middle V K) (w : Orient V K) :
    Steps.Evaluation (Program V K) :=
  ⟨⟨u,t,w⟩,[.load,.load,.load,.allocate,.store,.store,.store]⟩

def terminal (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (F : Finset V) (d : ℕ) (a : View V K) (y : Partial V K) : MM.Result (Output V K) :=
  let z := direction v β h owner F d y.2.1
  let p := assemble a.code y.2.2 z.value.code
  ⟨(y.1,z.value.tree,p.value),z.cost+(43+p.events.length)⟩

theorem terminal_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (owner : V → Option V)
    (F : Finset V) (d : ℕ) (a : View V K) (y : Partial V K) :
    interpret (output v β h) (terminal v β h owner F d a y) =
      Epoch.terminal v β h owner F d (view v β h a) (link v β h y) := by
  rw [Epoch.terminal,← direction_eq]
  rfl

def short (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c : ℤ) (d : ℕ)
    (x : Store V K) : MM.Result (Output V K) :=
  let o := direction v β h owner F d x
  let y := shortRun v u₀ β h mate t c d o.value.tree o.value.raw o.value.order
  let z := terminal v β h owner F y.value.1 o.value (extend y.value)
  ⟨z.value,o.cost+y.cost+z.cost+60⟩

theorem short_eq (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c : ℤ) (d : ℕ)
    (x : Store V K) :
    interpret (output v β h) (short v u₀ β h mate owner F t c d x) =
      Epoch.short v u₀ β h mate owner F t c d x := by
  rw [Epoch.short,← direction_eq,Epoch.terminal,← direction_eq]
  rfl

def long (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c u : ℤ)
    (x : Store V K) : MM.Result (Output V K) :=
  let o := direction v β h owner F v.len x
  let y := longRun v u₀ β h mate t c u o.value.tree o.value.raw o.value.order
  let z := terminal v β h owner F v.len o.value y.value
  ⟨z.value,o.cost+y.cost+z.cost+60⟩

theorem long_eq (v : Axis V) (u₀ : Axis (Polar.H V)) (β : MM.Bank) (h : 0 < b)
    (mate : V → V) (owner : V → Option V) (F t : Finset V) (c u : ℤ)
    (x : Store V K) :
    interpret (output v β h) (long v u₀ β h mate owner F t c u x) =
      Epoch.long v u₀ β h mate owner F t c u x := by
  rw [Epoch.long,← direction_eq,Epoch.terminal,← direction_eq]
  rfl

end
end FastLDMI.ClosedCapsule

/-! Selection and width come from the actual epoch. The stored width is the one used when producing every batch. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [DecidableEq V] [Field K] {v : Axis V} {β : MM.Bank} {b : ℕ}
variable [DecidableEq K]

def select (v : Axis V) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :=
  if u ≤ (v.len+1 : ℕ) then short v (v.sum v) β h mate owner F t c u.toNat x
  else long v (v.sum v) β h mate owner F t c u x

theorem select_eq (v : Axis V) (β : MM.Bank) (h : 0 < b) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :
    interpret (output v β h) (select v β h mate owner F t c u x) =
      Epoch.select v β h mate owner F t c u x := by
  rw [select,Epoch.select]
  split
  · exact short_eq ..
  exact long_eq ..

abbrev Return (V K : Type) := ℤ × Store V K × Saved V K

def result (v : Axis V) (β : MM.Bank) (r : Return V K) : Epoch.Output V K :=
  (r.1,r.2.1,saved v β r.2.2)

def storeWidth (h : 0 < b) (p : Program V K) : Steps.Evaluation (Saved V K) :=
  ⟨⟨b,h,p⟩,[.load,.load,.allocate,.store,.store]⟩

def travel (v : Axis V) (β : MM.Bank) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :
    MM.Result (Return V K) :=
  let d := Epoch.stages v.len u
  let j := Flight.lookup d d
  let q := select v β (Nat.succ_pos j.value) mate owner F t c u x
  let p := storeWidth (Nat.succ_pos j.value) q.value.2.2
  ⟨(q.value.1,q.value.2.1,p.value),j.cost+q.cost+(75+p.events.length)⟩

theorem travel_eq (v : Axis V) (β : MM.Bank) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K) :
    interpret (result v β) (travel v β mate owner F t c u x) =
      Epoch.travel v β mate owner F t c u x := by
  rw [Epoch.travel,← select_eq]
  rfl

theorem travel_run (v : Axis V) (β : MM.Bank) (mate : V → V)
    (owner : V → Option V) (F t : Finset V) (c u : ℤ) (x : Store V K)
    (X : Matrix V V K) :
    let a := (travel v β mate owner F t c u x).value.2.2
    agrees v β a.pos (run v β a.pos a.body X)
      ((Epoch.travel v β mate owner F t c u x).value.2.2 X) := by
  rw [← travel_eq]
  exact run_eq ..

end
end FastLDMI.ClosedCapsule
