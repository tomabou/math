import FastLDMI.Audit.Price.Transport
import FastLDMI.Audit.CallTree.Invocation

/-! # The guarded dispatcher ties the two command sequences together -/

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

abbrev Origin (m i : ℕ) (K : Type) := Source m i K (Raw.Page m i K)

def Matches (h : 0 < m) (s : Origin m i K) (j : Page p) : Prop :=
  ∀ d : Child (Raw.storage h p) (Raw.machine p) h s,
    commands d.numerical = itinerary j ∧
    d.start.output = Raw.lower Labeled.raw j.start ∧ d.last = Raw.lower Labeled.raw j.last

variable {x r : ChartNode m i (Global.Slot m i K)}
    {b : Numeric.Dispatch.Clock} {z : ChartNode m i (Raw.Page m i K)} {u : Log (Raw.machine p)}

theorem projected (bank : Covered p v k)
    (s : Raw.Guard (engine p) x.raw)
    (a : (Raw.restrict (engine p)).Digit x r b)
    (start : j.start = x) (run : Digit (Raw.machine p) (Raw.lower Labeled.raw x) z u) :
    commands u = itinerary j ∧ z = Raw.lower Labeled.raw j.last := by
  subst x
  obtain ⟨_,e,_⟩ := Digit.exists a
  obtain ⟨_,w,l⟩ := send_digit (Raw.forget (engine p)) s e
  obtain ⟨_,d,g⟩ := send_digit (Raw.maps p) s e
  have hl := j.path.unique bank.det w
  have hr := run.unique (Raw.deterministic bank) d
  refine ⟨?_,hr.1.trans (congrArg (Raw.lower Labeled.raw) hl.1.symm)⟩
  rw [hr.2,g,itinerary,hl.2,l,List.map_map]
  rfl

end FastLDMI.Audit.Price
