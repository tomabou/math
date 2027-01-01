import FastLDMI.Audit.Mass.Effect
import FastLDMI.Audit.MassTier.Main

/-! # Price-preserving lower callbacks -/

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

theorem after_maximum (g : (engine p).Good x A b) (a : (cache p v).clear x)
    (exec : (engine p).call x .maximum y c) :
    gauge y = gauge x.raw := by
  obtain ⟨s,h⟩ := engine_good g
  have clear : Global.Clear p.data.M x.raw := a
  obtain ⟨_,_,_,_,_,r⟩ := w.covered.fixed
  have e := Mass.maximum (cfg:=p.cfg) r s.actual h clear.clean
  rw [←s.mounted.1] at e
  let q := Tier.Maximum.run p.cfg x.raw.raw.digits x.raw.raw.mem
  have run : command p x.tree x.raw.raw .maximum (output x.raw.raw q.val) (q.time+1+15) :=
    chain_of (Action.eval q) (committed _)
  rw [compare_run w.covered exec run]
  exact e

theorem after_release (g : (engine p).Normal x A b) (a : (cache p v).active z x)
    (exec : (engine p).call x .release y c) :
    gauge y = gauge x.raw := by
  obtain ⟨s,h⟩ := engine_good g.toGood
  have now : Global.Active p v z x.raw := a
  cases t₀ : z.high with
  | true =>
    let r := cleared x.raw.raw x.raw.raw.mem
    have run : command p x.tree x.raw.raw .release r (3+(2+15)) := by
      apply decode_some now.phase
      exact branch_true t₀ (committed r)
    exact compare_run (r:=r) w.covered exec run
  | false =>
    have e := Mass.release (w.covered.low x.tree x.raw.raw.grid) s.actual h (now.low t₀).active
    rw [←s.mounted.1] at e
    let q := p.cfg.full x.raw.raw.digits false x.raw.raw.mem
    let r := cleared x.raw.raw q.val
    have run : command p x.tree x.raw.raw .release r (3+(2+(q.time+1+15))) := by
      apply decode_some now.phase
      apply branch_false t₀
      exact chain_of (Action.eval q) (committed r)
    rw [compare_run w.covered exec run]
    exact e


end
end FastLDMI.Audit.Mass
