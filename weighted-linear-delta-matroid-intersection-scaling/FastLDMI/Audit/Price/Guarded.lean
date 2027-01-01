import FastLDMI.Audit.Price.Placement

/-! # Matching a physical call at its exact arguments -/

namespace FastLDMI.Audit.Price
open LDMI Finset Numeric Numeric.Entry Numeric.Dispatch CallTree Global
open History
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {K : Type} [Field K] [DecidableEq K] {m i t W : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {h : 0 < m} {j : Page p} {l : List (Page p)} {A : Dual.Instance i K}
    {a : Scaling.Arg (Dual.Instance i K) i}
    {y old : Dual.Result m i (Global.Slot m i K)}

abbrev locked (h : 0 < m) (p : Bank m i K) :=
  Raw.guarded (programs h p) (engine p) h

variable {z : Dual.Result m i (Global.Slot m i K)} {u : ℕ}

theorem matches_first (bank : Covered p v k)
    (e : (tagged h A j).first a y t)
    (g : (locked h p).first a z u) : Matches h (.first a) j := by
  obtain ⟨_,_,x,_,_,entry,issued,_⟩ := e
  obtain ⟨_,_,_,m,f,_⟩ := g
  cases m with
  | run r =>
    have b := ((Global.det h p).functional bank.det h).first entry (.run r.1)
    have ss := issued.2.1.trans b.1
    obtain ⟨_,_,_,⟨_,d,_⟩,_⟩ := f
    intro q
    have c := ((Raw.determinate h p).functional (Raw.deterministic bank) h).first
      (show (Raw.storage h p).FirstRun h a q.start.output q.start.time from q.start.erase)
      (.run ((Raw.mounts h p).mount r.1))
    have w := q.path
    rw [c.1] at w
    obtain ⟨eq,endEq⟩ := projected bank r.2 d ss w
    refine ⟨eq,?_,endEq⟩
    rw [ss,c.1];rfl

theorem matches_next (bank : Covered p v k)
    (e : (tagged h A j).next (a,old) y t)
    (g : (locked h p).next (a,old) z u) :
    Matches h (.next (a,Raw.result Labeled.raw old)) j := by
  obtain ⟨_,_,x,_,_,_,_,entry,_,issued,_⟩ := e
  obtain ⟨_,_,_,m,f,_⟩ := g
  cases m with
  | run read r =>
    have b := ((Global.det h p).functional bank.det h).carry entry (.run read r.1)
    have ss := issued.2.1.trans b.1
    obtain ⟨_,_,_,⟨_,d,_⟩,_⟩ := f
    intro q
    have c := ((Raw.determinate h p).functional (Raw.deterministic bank) h).carry
      (show (Raw.storage h p).CarryRun (a,Raw.result Labeled.raw old) q.start.output
        q.start.time from q.start.erase)
      (.run ((Raw.mounts h p).extract read) ((Raw.mounts h p).mount r.1))
    have w := q.path
    rw [c.1] at w
    obtain ⟨eq,endEq⟩ := projected bank r.2 d ss w
    refine ⟨eq,?_,endEq⟩
    rw [ss,c.1];rfl

end FastLDMI.Audit.Price
