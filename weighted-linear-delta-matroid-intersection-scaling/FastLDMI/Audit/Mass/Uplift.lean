import FastLDMI.Audit.Mass.Effect

/-! # The upper common movement and its cache update -/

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

theorem common_high (w : Installed p v k)
    (g : (engine p).Good x A b) (a : (cache p v).ready z x)
    (hi : z.high = true)
    (ask : Query p.data x.tree x.raw.label P false z.cap)
    (width : x.tree.Width x.raw.label.chart P false (x.tree.limit z.cap (List.finRange m)) d)
    (unit : z.high = true → z.cap = some 1)
    (exec : (engine p).call x (Engine.upCommand x P false d) y c) :
    gauge y ≤ gauge x.raw + Fintype.card (Axes (Fin t) I) * (2:ℤ) := by
  obtain ⟨s,h⟩ := engine_good g
  have now : Global.Active p v z x.raw := a.1
  have live := now.high hi
  obtain ⟨G,C,ex,table,_⟩ := live.table
  rw [unit hi] at ask width
  obtain ⟨U,D,G',⟨j,op,_⟩,_⟩ :=
    w.covered.moves.high h s.actual.exact (live.base s h) table ask width
  have estimate := w.moves.high h (live.base s h) table ask width op
  let z₀ : Extra (Fin t) I K := ((G,x.raw.label.chart.mat),C)
  let C' := (p.high.update x.raw.raw.mem.active U C).val
  let δ := x.tree.prices d
  have e : p.motion.high (highInput x.tree x.raw.raw P z₀ d).val ((U,D),G') j := by
    change p.motion.high (scene x.tree x.raw.raw.grid x.raw.raw.mem
      x.raw.raw.digits P,G,d) ((U,D),G') j
    rw [live.exposed]
    exact op
  obtain ⟨j₀,put,_⟩ := lift_out p.cfg.left x.raw.raw δ p.high z₀ ((U,D),G')
  have run : command p x.tree x.raw.raw (.raise P false d δ)
      (lifted x.raw.raw δ ((U,D),G') x.raw.label.chart.mat C')
      (2+(3+(2+(3+(27+1+j+1+1+j₀))))) := by
    apply branch_false rfl
    apply decode_some now.phase
    apply branch_true hi
    apply decode_some ex
    exact chain_of (Action.run (op:=p.motion.high) (highInput x.tree x.raw.raw P z₀ d) e) put
  rw [compare_run w.covered exec run]
  exact estimate


end
end FastLDMI.Audit.Mass
