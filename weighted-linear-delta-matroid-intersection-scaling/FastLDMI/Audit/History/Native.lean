import FastLDMI.Audit.History.Bridge
import FastLDMI.Audit.History.Projected

/-! # The declared raw machine, without auxiliary labels or bound parameters -/

open Finset LDMI Sum
namespace FastLDMI.Audit.History
open Scaling Numeric Numeric.Dispatch Numeric.Entry Numeric.Entry.StorageOps Numeric.Entry.Code
  Global Tier.Install Tier.Service Tier.Tail

set_option synthInstance.maxSize 1500

variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K]
    {p : Global.Bank m i K} {v : Vouchers} {k : Global.Prices}
    {b c : Fin i → ℤ} {P : Entry.Canopy (Fin m) (Fin i) K}
    {y : Dual.Result m i (Global.Slot m i K)}
    {h : 0 < m} {W t : ℕ}

open Scaling.Driver
variable {A : Dual.Instance i K} {u z : StageAt m i K}
    {a : Arg (Dual.Instance i K) i} {j : Page p} {l : List (Page p)}

variable {answer : Fin i → Bool} {f : ℕ}
    (bank : Covered p v k) (size : 2*i+2 ≤ m)
    (rate : Rate (engine p).data.M (engine p).Q p.scale f)
    (alt : Alt A) (ok : ∃ d, Complete A d) (iso : First.isolated A)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound p.n W)

include bank size rate alt ok iso hc

theorem raw_iff :
    optimize (Raw.routines h p) (A,p.n,c) answer t ↔
    optimize (ordinary h p) (A,p.n,c) answer t := by
  have s := bank.supply h size
  obtain ⟨u,b,r,_,_⟩ := (Raw.licensed s).optimize h rate A alt ok iso c hc
  have g := (r u b).mpr ⟨rfl,rfl⟩
  have raw : optimize (Raw.routines h p) (A,p.n,c) u b := lowerRun (Raw.mounts h p) g
  have top : optimize (ordinary h p) (A,p.n,c) u b :=
    lowerRun (Raw.original (programs h p) (engine p)) g
  constructor
  · intro a
    obtain ⟨rfl,rfl⟩ :=
      (Scaling.Driver.optimizer (Raw.routines h p)).deterministic (Raw.fixed bank h) a raw
    exact top
  intro a
  obtain ⟨rfl,rfl⟩ :=
    (Scaling.Driver.optimizer (ordinary h p)).deterministic
      ((Global.det h p).functional bank.det h).deterministic a top
  exact raw

/-- The actual unlabelled integer optimizer has a unique checked price
history for precisely the same answer and duration. -/
theorem native :
    optimize (Raw.routines h p) (A,p.n,c) answer t ↔
      ∃! l, Recorded h p A l (A,p.n,c) answer t ∧ Checked p W l := by
  rw [raw_iff bank size rate alt ok iso hc,exact_history bank size rate alt ok iso hc]
  constructor
  · rintro ⟨l,p,q⟩
    exact ⟨l,⟨p,q⟩,fun _ z => canonical bank z.1 p⟩
  exact ExistsUnique.exists

end FastLDMI.Audit.History
