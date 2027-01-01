import FastLDMI.Audit.Mass.Effect

/-! # Following the actual forward and lower common movements -/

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

theorem forward (g : (engine p).Good x A b) (a : (cache p v).clear x)
    (ask : Query p.data x.tree x.raw.label P true none) (pick : (cache p v).picked x P)
    (width : x.tree.Width x.raw.label.chart P true (x.tree.limit none (List.finRange m)) d)
    (exec : (engine p).call x (Engine.upCommand x P true d) y c)
    (bound : Dual.WidthBound l d) (size : History.Small l B) :
    gauge y ≤ gauge x.raw + (2*p.n:ℤ) * (Fintype.card (Axes (Fin t) I) * (4*B:ℤ)) := by
  obtain ⟨s,h⟩ := engine_good g
  have clr : Global.Clear p.data.M x.raw := a
  obtain ⟨U,D,⟨j,op,_⟩,_⟩ :=
    w.covered.moves.advance h s.actual clr.clean (clr.plain s h) ask pick width
  have estimate := w.moves.advance (f:=x.raw.raw.mem.snap) h (clr.plain s h) ask pick width op
    (Int.natCast_nonneg B) (fun i _ => (bound i).trans size.shift)
  let δ := x.tree.prices d
  have e : p.motion.advance (askInput x.tree x.raw.raw P d).val (U,D) j := by
    change p.motion.advance (scene x.tree x.raw.raw.grid x.raw.raw.mem
      x.raw.raw.digits P,d) (U,D) j
    rw [s.mounted.1]
    exact op
  obtain ⟨t,put,_⟩ := move_out p.cfg.left x.raw.raw δ false (U,D)
  have run : command p x.tree x.raw.raw (.raise P true d δ)
      (changedTo x.raw.raw δ false (U,D)) (2+(16+1+j+1+1+t)) := by
    apply branch_true rfl
    exact chain_of (Action.run (op:=p.motion.advance) (askInput x.tree x.raw.raw P d) e) put
  rw [compare_run w.covered exec run]
  exact estimate

theorem common_low (g : (engine p).Good x A b) (a : (cache p v).ready z x)
    (lo : z.high = false)
    (ask : Query p.data x.tree x.raw.label P false z.cap)
    (width : x.tree.Width x.raw.label.chart P false (x.tree.limit z.cap (List.finRange m)) d)
    (exec : (engine p).call x (Engine.upCommand x P false d) y c)
    (bound : Dual.WidthBound l d) (size : History.Small l B) :
    gauge y ≤ gauge x.raw + Fintype.card (Axes (Fin t) I) * (4*B:ℤ) := by
  obtain ⟨s,h⟩ := engine_good g
  have t₀ := ready_trial s a lo
  obtain ⟨U,D,j,op,_⟩ := w.covered.moves.low h s.actual t₀ ask width
  have estimate := w.moves.low h s.actual t₀ ask width op
    (fun i _ => (bound i).trans size.shift)
  let δ := x.tree.prices d
  have e : p.motion.low z (askInput x.tree x.raw.raw P d).val (U,D) j := by
    change p.motion.low z (scene x.tree x.raw.raw.grid x.raw.raw.mem
      x.raw.raw.digits P,d) (U,D) j
    rw [s.mounted.1]
    exact op
  obtain ⟨t,put,_⟩ := move_out p.cfg.left x.raw.raw δ z.marked (U,D)
  have now : Global.Active p v z x.raw := a.1
  have run : command p x.tree x.raw.raw (.raise P false d δ)
      (changedTo x.raw.raw δ z.marked (U,D)) (2+(3+(2+(16+1+j+1+1+t)))) := by
    apply branch_false rfl
    apply decode_some now.phase
    apply branch_false lo
    exact chain_of (Action.run (op:=p.motion.low z) (askInput x.tree x.raw.raw P d) e) put
  rw [compare_run w.covered exec run]
  exact estimate


end
end FastLDMI.Audit.Mass
