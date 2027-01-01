import FastLDMI.Execution.Boundary.Leaf

/-! # The seven runtime fields and the two projections on a stored page -/

open LDMI
namespace FastLDMI.Boundary
open CallTree Global Tier Tier.Panel Numeric Numeric.Entry
noncomputable section

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3600
set_option maxHeartbeats 280000

variable {A B C K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
variable {p : Bank m i K}
variable [Field K] [DecidableEq K]
open Script
variable (p)

/-- The stores attached to the seven bindings populate the new page.
Sealing the tuple returns its handle. -/
def commit (r : Raw.Page m i K) : Script p (Raw.Page m i K) := do
  let a ← slot r.seed
  let b ← slot r.digits
  let g ← slot r.grid
  let x ← slot r.mem
  let phase ← slot r.phase
  let extra ← slot r.extra
  let scratch ← slot r.scratch
  build (Runtime.mk a b g x phase extra scratch)

def forest (r : Raw.Page m i K) : Script p (Arbor.Store V K) := do
  let x ← slot r.mem
  let y ← slot x.snap
  slot y.tree

def bits (r : Raw.Page m i K) : Script p (I → Bool) := do
  let x ← slot r.mem
  let y ← slot x.snap
  let z ← slot y.saved
  let o ← slot z.saved
  table p.cfg.right (bit o)

def arguments (j : ℕ) : Script p (ℕ × ℕ × ℕ × ℕ) := do
  let a ← pair p.cut j
  let b ← pair p.data.M a
  pair p.n b

theorem commit_eq (r : Raw.Page m i K) : Same (commit p r) (Global.commit r) := by
  unfold commit Global.commit
  iterate 7
    apply Same.seq
    · exact Same.slot _
    intro
  exact Same.build _

theorem forest_eq (r : Raw.Page m i K) : Same (forest p r) (fetchStore r) := by
  unfold forest fetchStore
  exact Same.seq (Same.slot _) fun _ => Same.seq (Same.slot _) fun _ => Same.slot _

theorem bits_eq (r : Raw.Page m i K) : Same (bits p r) (fetchBits p r) := by
  unfold bits fetchBits
  iterate 4
    apply Same.seq
    · exact Same.slot _
    intro
  apply Same.table
  exact fun _ => Same.bit _ _

theorem arguments_eq (j : ℕ) :
    Same (arguments p j) (zoneArgs p.n p.data.M p.cut j) := by
  unfold arguments zoneArgs
  exact Same.seq (Same.pair _ _) fun _ => Same.seq (Same.pair _ _) fun _ => Same.pair _ _

end
end FastLDMI.Boundary
