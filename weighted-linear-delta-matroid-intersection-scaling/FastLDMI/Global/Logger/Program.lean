import FastLDMI.Global.Logger.Weight

/-! # Single execution of the logger from a raw bounded value table -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Logger
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  TS2.Recursive
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N D n h u α f : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a : ℝ} {G : MM.Kernels}


open Numeric.Entry.StorageOps

variable {x y : EntryValue i K} {z : Result i K} {s : Bundle i K} {l : List (PairTable i K)}
    {A : First.M i K} {B : ChartMat i K} {b c : Fin i → ℤ} {γ : ℕ}


open Pulse

def ingest (p : Bank (rows i) i K) (j : First.M i K × (Fin i → ℕ)) := do
  let a ← Pulse.fst j
  let x ← Pulse.snd j
  let w ← tab p.cfg.right fun i => do
    let n ← read x i
    scalar .ofNat n
  let n ← scalar .ofNat p.n
  let r ← Pulse.join n w
  Pulse.join a r

def deliver (j : Bundle i K) := do
  let r ← Pulse.fst j
  let y ← Pulse.snd r
  let s ← ref y.raw
  let u ← fetchStore s.raw
  let l ← Pulse.snd j
  Pulse.join u l

def logger (p : Bank (rows i) i K) : Logger i K := fun j =>
  Action.chain (Action.invoke (Scaling.Driver.solve (routines p)) (ingest p j))
    fun s => Action.calcOn (deliver s)

theorem logger_det (w : Covered p v k) : Task.Deterministic (logger p) := by
  intro j
  exact Action.Unique.chain
    (Action.unique_invoke (op:=Scaling.Driver.solve (routines p))
      (Scaling.Driver.deterministic (deterministic w)) (ingest p j))
    (fun s => Action.unique_calc (deliver s))

theorem ingest_val (p : Bank (rows i) i K) (A : First.M i K) (a : Fin i → ℕ) :
    (ingest p (A,a)).val = (A,(p.n:ℤ),integer a) := by
  simp only [ingest,bind_val,Pulse.fst,Pulse.snd,Pulse.join,ref_val,tab_val,Pulse.scalar,Unary.apply]
  rfl

theorem ingest_time (p : Bank (rows i) i K) (A : First.M i K) (a : Fin i → ℕ) :
    (ingest p (A,a)).time ≤ 100+30*i := by
  have z := tab_le p.cfg.right (p:=fun j => do
    let n ← read a j
    scalar .ofNat n) (n:=7) (fun _ => le_rfl)
  rw [Axis.length_eq,Fintype.card_fin] at z
  simp only [ingest,bind_val,bind_time,Pulse.fst,Pulse.snd,Pulse.join,Pulse.scalar,ref_time] at z ⊢
  omega

theorem delivery_time (s : Bundle i K) : (deliver s).time ≤ 32 := by
  change 3+(3+(2+(5+1+(3+4)))) ≤ 32
  decide

end
end FastLDMI.Global.Logger
