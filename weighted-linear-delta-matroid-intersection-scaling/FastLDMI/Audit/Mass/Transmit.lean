import FastLDMI.Audit.Mass.Pin
import FastLDMI.Audit.Price.Transport

/-! # Projecting the input certificates to the exact recorded requests -/

namespace FastLDMI.Audit.Mass
open LDMI Numeric Numeric.Entry Numeric.Dispatch CallTree Global History
noncomputable section
set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2500
set_option maxRecDepth 3700

variable {K : Type} [Field K] [DecidableEq K] {m i t W : ℕ}
    {p : Global.Bank m i K} {v : Global.Vouchers} {k : Global.Prices}
    {h : 0 < m} {j : Page p} {l : List (Page p)} {A : Dual.Instance i K}
    {a : Scaling.Arg (Dual.Instance i K) i}
    {y old : Dual.Result m i (Global.Slot m i K)}

def Stamped (v : Vouchers) (j : Page p) : Prop :=
  ∀ a ∈ commands j.log, Domain (engine p) (Global.cache p v) a.source a.request

abbrev overseen (h : 0 < m) (p : Global.Bank m i K) (v : Vouchers) :=
  Raw.guarded (programs h p) (pin (engine p) (Global.cache p v)) h

theorem stamp {x r : ChartNode m i (Global.Slot m i K)} {b : Numeric.Dispatch.Clock}
    (bank : Covered p v k)
    (s : Raw.Guard (pin (engine p) (Global.cache p v)) x.raw)
    (a : (Raw.restrict (pin (engine p) (Global.cache p v))).Digit x r b)
    (start : j.start = x) : Stamped v j := by
  subst x
  obtain ⟨_,e,_⟩ := Digit.exists a
  obtain ⟨_,w,d⟩ := Price.send_digit (unpin (engine p) (Global.cache p v)) s e
  have z := j.path.unique bank.det w
  intro q m
  rw [z.2,d] at m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact u.run.1.2

variable {z : Dual.Result m i (Global.Slot m i K)} {u : ℕ}

theorem stamp_first (bank : Covered p v k)
    (e : (tagged h A j).first a y t)
    (g : (overseen h p v).first a z u) : Stamped v j := by
  obtain ⟨_,_,x,_,_,entry,issued,_⟩ := e
  obtain ⟨_,_,_,m,f,_⟩ := g
  cases m with
  | run r =>
    have b := ((Global.det h p).functional bank.det h).first entry (.run r.1)
    obtain ⟨_,_,_,⟨_,d,_⟩,_⟩ := f
    exact stamp bank r.2 d (issued.2.1.trans b.1)

theorem stamp_next (bank : Covered p v k)
    (e : (tagged h A j).next (a,old) y t)
    (g : (overseen h p v).next (a,old) z u) : Stamped v j := by
  obtain ⟨_,_,x,_,_,_,_,entry,_,issued,_⟩ := e
  obtain ⟨_,_,_,m,f,_⟩ := g
  cases m with
  | run read r =>
    have b := ((Global.det h p).functional bank.det h).carry entry (.run read r.1)
    obtain ⟨_,_,_,⟨_,d,_⟩,_⟩ := f
    exact stamp bank r.2 d (issued.2.1.trans b.1)


end
end FastLDMI.Audit.Mass
