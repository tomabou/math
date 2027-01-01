import FastLDMI.Audit.History.Canonical
import FastLDMI.Audit.History.Dispatch

/-! # Deterministic price history of the physical digit solver -/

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

variable {f : ℕ}
    (bank : Covered p v k) (size : 2*i+2 ≤ m)
    (rate : Rate (engine p).data.M (engine p).Q p.scale f)
    (alt : Alt A) (ok : ∃ d, Complete A d) (iso : First.isolated A)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound p.n W)

include bank size rate alt ok iso hc

theorem checked {answer : Fin i → Bool}
    (r : Recorded h p A l (A,p.n,c) answer t) : Checked p W l := by
  obtain ⟨s,q,b⟩ := (exact_history bank size rate alt ok iso hc).mp r.erase
  obtain rfl := canonical bank r q
  exact b

/-- Every physical command and every carry is covered by the same
history-dependent bound. No argument specifies that history. -/
theorem optimizer (h : 0 < m) :
    ∃ y t l,
      (∀ z a, optimize (ordinary h p) (A,p.n,c) z a ↔ z = y ∧ a = t) ∧
      (∀ z a s, Recorded h p A s (A,p.n,c) z a ↔ z = y ∧ a = t ∧ s = l) ∧
      Checked p W l ∧ Minimum (Complete A) c (Scaling.support y) ∧
      t ≤ (horizon p.n W + 1) *
        (Entries.priceBound (engine p) (StorageOps.cost p.n (installCost p.n) (extractCost p.n))
          (readCost i+2) f (7*weightPrice v k) + 1024*p.n) + 2 := by
  obtain ⟨y,t,g,a,b⟩ := (bank.supply h size).optimize h rate A alt ok iso c hc
  obtain ⟨l,r,m⟩ := (exact_history bank size rate alt ok iso hc (h:=h)).mp
    ((g y t).mpr ⟨rfl,rfl⟩)
  refine ⟨y,t,l,g,?_,m,a,b⟩
  intro z u s
  constructor
  · intro q
    obtain ⟨rfl,rfl⟩ := (g z u).mp q.erase
    exact ⟨rfl,rfl,canonical bank q r⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact r

end FastLDMI.Audit.History
