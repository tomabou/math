import FastLDMI.Global.Raw.Store

/-! # Recording paid gauges from the physical pages -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Raw
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {q : Bank m i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {G : MM.Kernels}

open TS2.Recursive (PairTable Logging)
variable {p : Bank (rows i) i K} {A : First.M i K} {b : Fin i → ℤ}
    {s : Logger.Bundle i K}


abbrev Bundle (i : ℕ) (K : Type) :=
  Answer i (ChartNode (rows i) i (Page (rows i) i K)) × List (PairTable i K)

def erase (s : Logger.Bundle i K) : Bundle i K :=
  (result Labeled.raw s.1,s.2)

def dump (p : Bank (rows i) i K) (x : Page (rows i) i K) := do
  let tree ← fetchStore x
  let u ← Unroll.unroll p.cfg.both tree
  let first ← Pulse.fst u
  Harvest.Code.gauge p.cfg.right first

def report (p : Bank (rows i) i K) : Routines (First.M i K) (Bundle i K) i where
  first j s t := ∃ k, (routines (Logger.room i) p).first j s.1 k ∧
    s.2 = [] ∧ t = Logger.firstClock k
  next j s t :=
    let w := dump p j.2.1.2.raw
    ∃ k, (routines (Logger.room i) p).next (j.1,j.2.1) s.1 k ∧
      s.2 = w.val :: j.2.2 ∧ t = Logger.nextClock k w.time

theorem report_det (w : Covered p v k) : (report p).Deterministic := by
  have d := fixed w (Logger.room i)
  constructor
  · rintro j ⟨x,l⟩ ⟨y,t⟩ _ _ ⟨_,a,rfl,rfl⟩ ⟨_,b,rfl,rfl⟩
    obtain ⟨e,rfl⟩ := d.1 a b
    exact ⟨Prod.ext e rfl,rfl⟩
  rintro j ⟨x,l⟩ ⟨y,t⟩ _ _ ⟨_,a,rfl,rfl⟩ ⟨_,b,rfl,rfl⟩
  obtain ⟨e,rfl⟩ := d.2 a b
  exact ⟨Prod.ext e rfl,rfl⟩

def deliver (j : Bundle i K) := do
  let r ← Pulse.fst j
  let y ← Pulse.snd r
  let s ← Pulse.ref y.raw
  let u ← fetchStore s
  let l ← Pulse.snd j
  Pulse.join u l

theorem deliver_erase (s : Logger.Bundle i K) :
    deliver (erase s) = Logger.deliver s := by
  simp only [deliver,Logger.deliver,erase,result,lower]
  rfl

def logger (p : Bank (rows i) i K) : TS2.Recursive.Logger i K := fun j =>
  Action.chain (Action.invoke (Scaling.Driver.solve (report p)) (Logger.ingest p j))
    fun s => Action.calcOn (deliver s)

theorem logger_det (w : Covered p v k) : Task.Deterministic (logger p) := by
  intro j
  exact Action.Unique.chain
    (Action.unique_invoke (op:=Scaling.Driver.solve (report p))
      (Scaling.Driver.deterministic (report_det w)) (Logger.ingest p j))
    (fun s => Action.unique_calc (deliver s))

end
end FastLDMI.Global.Raw
