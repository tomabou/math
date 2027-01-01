import FastLDMI.Audit.History.Callbacks

/-! # All callbacks in the physical optimization pass, with the same clocks -/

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
variable {A : Dual.Instance i K} {x z : StageAt m i K} {f : ℕ}
    (bank : Covered p v k) (size : 2*i+2 ≤ m)
    (rate : Rate (engine p).data.M (engine p).Q p.scale f)
    (alt : Alt A) (ok : ∃ d, Complete A d) (iso : First.isolated A)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound p.n W)

include bank size rate alt ok iso hc

theorem chain
    (state : Dual.Correct (engine p) (Global.cache p v) A x)
    (r : Shield.Chain p.n W c (ordinary h p) x z t) :
    digitLoop (linked h p A W) x z t := by
  have s := bank.supply h size
  induction r with
  | stop x _ _ e => exact .stop x e
  | step hold width go act _ _ ih =>
    have bound := ((hold.step go act).1).bounded bank.pos hc
    obtain ⟨run,after⟩ := Dual.next s rate alt ok iso state bound (h:=h) act
    exact .step go (refine bank size state width run) (ih after)

theorem replay (answer : Fin i → Bool) (ticks : ℕ) :
    optimize (ordinary h p) (A,p.n,c) answer ticks ↔
      optimize (linked h p A W) (A,p.n,c) answer ticks := by
  refine ⟨?_,fun r => erase.map r⟩
  rintro ⟨out,q,l,solve,last,rfl⟩
  obtain ⟨z,_,_,⟨x,_,_,initial,r,rfl⟩,finish,rfl⟩ :=
    (Shield.exact_run bank.pos hc).mp solve
  obtain ⟨head,state⟩ := Dual.start (bank.supply h size) rate alt ok iso hc (h:=h) initial
  have tail := chain bank size rate alt ok iso hc state (h:=h) r
  exact ⟨out,_,l,⟨z,_,_,⟨x,_,_,head,tail,rfl⟩,finish,rfl⟩,last,rfl⟩

end FastLDMI.Audit.History
