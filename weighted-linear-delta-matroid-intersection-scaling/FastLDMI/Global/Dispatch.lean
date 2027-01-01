import FastLDMI.Global.Reset

/-! # Physical command interpreter -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

variable {t m : ℕ} {cpu : Machine t m I K} {dsk : Runtime (Fin t) I K (Fin m)}
  {cell : State t m I K} {node : Frame t m I K}

open Numeric.Machine

variable [DecidableEq K]

def command (p : Machine t m I K) (B : HeapTree t m) (r : Runtime (Fin t) I K (Fin m)) :
    Request (Fin t) (Fin m) → Action (Runtime (Fin t) I K (Fin m))
  | .reset => resetAction p r
  | .watch => storeBand (p.high.watch r.digits) r
  | .batch => storeBand (p.high.batch r.digits) r
  | .maximum =>
      chain (calcOn (Tier.Maximum.run p.cfg r.digits r.mem)) fun x =>
        calcOn (commit (output r x))
  | .consume mark =>
      chain (calcOn (Lower.consume p.cfg p.pricer r.digits mark r.mem)) fun x =>
        calcOn (commit (output r x))
  | .prepare L =>
      chain (Action.invoke (Tail.prepare p.cfg p.pricer r.digits p.base p.power)
        (Pulse.join r.mem L)) fun x => calcOn (commit (output r x))
  | .release =>
      decode r.phase fun z =>
        branch z.high
          (calcOn (commit (cleared r r.mem)))
          (chain (calcOn (p.cfg.full r.digits false r.mem)) fun x =>
            calcOn (commit (cleared r x)))
  | .sizes =>
      chain (Action.invoke p.motion.sizes (sizeInput B r)) fun w =>
        calcOn (writeAnswer r w)
  | .width P ind h =>
      let form := askInput B r P h
      chain (branch ind (Action.invoke p.motion.individual form)
        (decode r.phase fun z => Action.invoke (p.motion.trial z) form)) fun w =>
          calcOn (writeAnswer r w)
  | .raise P ind a δ =>
      let form := askInput B r P a
      branch ind
        (chain (Action.invoke p.motion.advance form) fun j =>
          calcOn (writeMove p.cfg.left r δ false j))
        (decode r.phase fun z =>
          branch z.high
            (decode r.extra fun e =>
              chain (Action.invoke p.motion.high (highInput B r P e a)) fun j =>
                calcOn (writeLift p.cfg.left r δ p.high e j))
            (chain (Action.invoke (p.motion.low z) form) fun j =>
              calcOn (writeMove p.cfg.left r δ z.marked j)))
  | .align _ => calcOn (ref r)

/-- The enclosing numerical call pays for its command fields (including
the tree, request tag and input payload). This entry point loads the seven
fields of the runtime record. Every continuation receives physical data. -/
def execute (p : Machine t m I K) (B : HeapTree t m) (r : Runtime (Fin t) I K (Fin m))
    (q : Request (Fin t) (Fin m)) :=
  chain (calcOn (commit r)) fun x => command p B x q

theorem entered {B : HeapTree t m} {q : Request (Fin t) (Fin m)}
    {out : Runtime (Fin t) I K (Fin m)} (w : command cpu B dsk q out d) :
    execute cpu B dsk q out (16+d) := chain_of (committed dsk) w

theorem command_det (w : Rack.Serves cpu.high (Fin m) cpu.data cpu.n R τ fee)
    (a : Motion.Widths cpu.motion cpu.data (List.finRange m) cpu.n cpu.scale κ)
    (b : Motion.Moves cpu.motion cpu.data (List.finRange m) cpu.n cpu.scale κ)
    (B : HeapTree t m) (r : Runtime (Fin t) I K (Fin m)) (q : Request (Fin t) (Fin m)) :
    Unique (command cpu B r q) := by
  cases q
  · exact reset_unique (cpu:=cpu) w.build_det r
  · exact storeBand_det (p:=cpu.high.watch _) (w.watch_det _) r
  · exact storeBand_det (p:=cpu.high.batch _) (w.batch_det _) r
  · apply Unique.chain
    · apply unique_calc
    intro
    apply unique_calc
  · apply Unique.chain
    · apply unique_calc
    intro
    apply unique_calc
  · apply Unique.chain
    · apply unique_invoke
      exact Tail.unique cpu.cfg cpu.pricer r.digits cpu.base cpu.power
    intro
    apply unique_calc
  · apply unique_decode
    intro
    apply unique_branch
    · apply unique_calc
    apply Unique.chain
    · apply unique_calc
    intro
    apply unique_calc
  · apply Unique.chain
    · apply unique_invoke
      exact a.sizes_det
    intro
    apply unique_calc
  · apply Unique.chain
    · apply unique_branch
      · apply unique_invoke
        exact a.individual_det
      apply unique_decode
      intro
      apply unique_invoke
      exact a.trial_det _
    intro
    apply unique_calc
  · apply unique_branch
    · apply Unique.chain
      · apply unique_invoke
        exact b.advance_det
      intro
      apply unique_calc
    apply unique_decode
    intro
    apply unique_branch
    · apply unique_decode
      intro
      apply Unique.chain
      · apply unique_invoke
        exact b.high_det
      intro
      apply unique_calc
    apply Unique.chain
    · apply unique_invoke
      exact b.low_det _
    intro
    apply unique_calc
  · apply unique_calc

end
end FastLDMI.Global
