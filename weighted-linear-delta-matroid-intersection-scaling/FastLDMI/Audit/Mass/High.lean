import FastLDMI.Audit.Mass.Effect

/-! # Both upper callbacks in the command log -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral Global Global.Covered
  Global.Action Pulse Numeric.Machine
noncomputable section

set_option maxHeartbeats 330000
set_option synthInstance.maxSize 2700
set_option maxRecDepth 3900

variable {t m : ℕ} {K I : Type} [Field K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {p : Global.Machine t m I K} {v : Vouchers} {k : Global.Prices}
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ} {z : Zone}
    {x : Global.Frame t m I K} {y : Global.State t m I K}
    {q : Request (Fin t) (Fin m)} {P : Finset (Fin m)} {d : Fin m → ℕ} {c j B : ℕ}
    {l : Dual.Limits}

variable (w : Installed p v k)
include w

theorem watch (g : (engine p).Normal x A b) (c₀ : (cache p v).active z x)
    (bnd : (cache p v).height x ≤ (engine p).peak) (top : z.high = true)
    (live : 128*(engine p).data.M < ((engine p).live x).card)
    (f : ∀ i, (((engine p).face x).marks i).seen = none)
    (exec : (engine p).call x .watch y c) :
    gauge y ≤ gauge x.raw + 32*(p.n:ℤ)^3 := by
  obtain ⟨s,h⟩ := engine_good g.toGood
  have a : Global.Active p v z x.raw := c₀
  have d := a.high top
  obtain ⟨G,C,e,j,ready⟩ := d.table
  have h₀ := w.covered.heightBound (x:=x) live bnd
  obtain ⟨q,t,op,_⟩ := w.covered.major.watch h s.actual.exact (d.base s h) j ready h₀ live f
  have run : command p x.tree x.raw.raw .watch (report x.raw.raw q)
      (3+(4+1+t+1+1+23)) := report_run (op:=p.high.watch _) d e op
  rw [compare_run w.covered exec run]
  exact w.high.watch h s.actual.exact (d.base s h) j ready h₀ live f op

theorem batch (g : (engine p).Normal x A b) (c₀ : (cache p v).active z x)
    (bnd : (cache p v).height x ≤ (engine p).peak) (top : z.high = true)
    (live : 128*(engine p).data.M < ((engine p).live x).card)
    (seen : Chart.Seen ((engine p).face x).marks ((engine p).face x).origin)
    (exec : (engine p).call x .batch y c) :
    gauge y ≤ gauge x.raw + 32*(p.n:ℤ)^3 := by
  obtain ⟨s,h⟩ := engine_good g.toGood
  have a : Global.Active p v z x.raw := c₀
  have d := a.high top
  obtain ⟨G,C,e,j,ready⟩ := d.table
  have h₀ := w.covered.heightBound (x:=x) live bnd
  obtain ⟨q,t,_,_,op,_⟩ := w.covered.major.batch h s.actual.exact (d.base s h) j ready
    h₀ live seen (observed d seen)
  have run : command p x.tree x.raw.raw .batch (report x.raw.raw q)
      (3+(4+1+t+1+1+23)) := report_run (op:=p.high.batch _) d e op
  rw [compare_run w.covered exec run]
  exact w.high.batch h s.actual.exact (d.base s h) j ready h₀ live seen (observed d seen) op


end
end FastLDMI.Audit.Mass
