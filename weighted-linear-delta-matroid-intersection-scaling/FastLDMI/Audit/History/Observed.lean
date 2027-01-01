import FastLDMI.Audit.History.Read
import FastLDMI.DualBounds
import FastLDMI.Global.Licensed

/-! # A physical history quantity at the previous digit boundary -/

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

/-- The store just read to issue the next digit. -/
abbrev store (y : Dual.Result m i (Global.Slot m i K)) :=
  y.2.raw.raw.mem.snap.tree

def feeCap (n W : ℕ) := (Dual.chargeLimit n W).toNat

def Observed (p : Global.Bank m i K) (W : ℕ)
    (y : Dual.Result m i (Global.Slot m i K))
    (P : Entry.Canopy (Fin m) (Fin i) K) :=
  Recovered ((engine p).face y.2).chart (feeCap p.n W) (store y) P

theorem observe {A : Dual.Instance i K}
    (bank : Covered p v k) (size : 2*i+2 ≤ m)
    (width : Dual.rangeBound b ≤ Scaling.Driver.Shield.width p.n W)
    (old : Saved (engine p) (Global.cache p v) (Complete A) b y)
    (read : (programs h p).forest y.2.raw P t) :
    Observed p W y P := by
  obtain ⟨⟨_,B,_,done⟩,clear⟩ := old
  obtain ⟨s,a⟩ := engine_good done.normal.toGood
  have u : Global.Clear p.data.M y.2.raw := clear
  obtain ⟨L,f⟩ := (s.actual.finish u.clean a).forest
  obtain ⟨j,run,_⟩ := read
  apply recovered_read (bank.capacity size) a.origin.1 f run
  let d : Dual.Limits := ⟨p.n,Scaling.Driver.Shield.width p.n W,0,0⟩
  have w : Dual.DataBound d b :=
    ⟨bank.dim.pairs,fun i => (Dual.range_spec b i).trans (Int.ofNat_le.mpr width)⟩
  have r : Dual.Band d d.rounds (((engine p).face y.2).snap y.2.tree) := by
    intro i
    have a : BoundedMark (quota p.n) (((engine p).face y.2).marks i).z :=
      done.marks i
    unfold BoundedMark at a
    change |(((engine p).face y.2).marks i).z - (base (quota p.n) : ℤ)| ≤ (quota p.n : ℤ)
    exact abs_le.mpr (by constructor <;> omega)
  intro i
  have q : |((engine p).face y.2).chart.fee i| ≤ Dual.chargeLimit p.n W :=
    r.fee w done.normal.valid i
  unfold feeCap
  exact (abs_le.mp q).2.trans (by omega)

end FastLDMI.Audit.History
