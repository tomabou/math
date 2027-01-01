import FastLDMI.Global.Concrete.Account

/-! # Erasing the entire accounting interface from physical executions -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Concrete
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical Finder
noncomputable section

set_option synthInstance.maxSize 2300
set_option maxRecDepth 3000
variable {K : Type} [Field K] [DecidableEq K] {m i n u N D M B : ℕ} {data : Label m i}
  {T I : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]

def clean (p : Bank m i K) : Bank m i K := { p with high := clear p.high }

theorem command_eq (p : Bank m i K) (b : Numeric.HeapTree (width m i) m)
    (r : Raw.Page m i K) (q : Request (Term m i) (Fin m)) :
    command (clean p) b r q = command p b r q := by
  cases q <;> rfl

theorem execute_eq (p : Bank m i K) : execute (clean p) = execute p := by
  funext b r q
  unfold execute
  simp only [command_eq]

theorem machine_eq (p : Bank m i K) : Raw.machine (clean p) = Raw.machine p := by
  unfold Raw.machine
  rw [execute_eq]
  rfl

theorem storage_eq (p : Bank m i K) (h : 0 < m) :
    Raw.storage h (clean p) = Raw.storage h p := rfl

theorem logger_eq (p : Bank (rows i) i K) : Raw.logger (clean p) = Raw.logger p := by
  unfold Raw.logger Raw.report Raw.routines
  simp only [machine_eq,storage_eq]
  rfl

end
end FastLDMI.Global.Concrete
