import FastLDMI.Global.Local

/-! # Dispatching a common capped or uncapped low movement -/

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

namespace Covered
variable {k : Prices} (w : Covered cpu v k)
    {A₀ : Mat (Axes (Fin t) I) K} {b : I → ℤ}

include w

theorem license_low {x z P d} :
    (engine cpu).Good x A₀ b → (cache cpu v).ready z x → (cache cpu v).height x ≤ (engine cpu).peak →
    z.high = false → Query (engine cpu).data x.tree ((engine cpu).face x) P false z.cap →
    x.tree.Width ((engine cpu).face x).chart P false (x.tree.limit z.cap (List.finRange m)) d →
    (z.high = true → z.cap = some 1) →
    ∃ out p, (engine cpu).call x (Engine.upCommand x P false d) out p ∧
    (engine cpu).views.ok (x.tree.shorten d) out ∧ (engine cpu).views.face out = ((engine cpu).face x).raise (x.tree.prices d) ∧
    (cache cpu v).active z ⟨x.tree.shorten d,out⟩ ∧
      (cache cpu v).height ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).height x + rise (engine cpu).data.M z ∧ ∀ i ∈ P,
      p + (cache cpu v).reserve z ⟨x.tree.shorten d,out⟩ ≤ (cache cpu v).reserve z x + unitCost cpu v k*breadth (engine cpu).data.M cpu.scale z (d i) := by
  intro g c _ low q width _
  obtain ⟨s,h⟩ := engine_good g
  obtain ⟨U,D,j,op,post,norm,cert,ord,price⟩ := w.moves.low h s.actual
    (ready_trial s c low) q width
  let δ := x.tree.prices d
  have e : cpu.motion.low z (askInput x.tree x.raw.raw P d).val (U,D) j := by
    change cpu.motion.low z (scene x.tree x.raw.raw.grid x.raw.raw.mem
      x.raw.raw.digits P,d) (U,D) j
    rw [s.mounted.1]
    exact op
  obtain ⟨t,put,pay⟩ := move_out cpu.cfg.left x.raw.raw δ z.marked (U,D)
  have now : Active cpu v z x.raw := c.1
  have run : command cpu x.tree x.raw.raw (.raise P false d δ)
      (changedTo x.raw.raw δ z.marked (U,D)) (2+(3+(2+(16+1+j+1+1+t)))) := by
    apply branch_false rfl
    apply decode_some now.phase
    apply branch_false low
    exact chain_of (Action.run (op:=cpu.motion.low z) (askInput x.tree x.raw.raw P d) e) put
  have h' := h.raise List.mem_finRange (independent q) width
  let out := travel x.raw δ z.marked (U,D)
  have e' := low_travel s now low h' post norm cert ord w.size
  refine ⟨out,_,graph x run rfl,e'.1,rfl,e'.2,?_,?_⟩
  · change pressure cpu.data.M x.raw.label.chart.live U ≤ _
    rw [pressure_low (now.low low).small]
    exact Nat.zero_le _
  intro i a
  have f := w.low_bill (cpu.data.large.trans_le (breadth_least _ _ z (d i))) pay (price i a)
  change 16+(2+(3+(2+(16+1+j+1+1+t)))) + reserve cpu v z out ≤
    reserve cpu v z x.raw + unitCost cpu v k*breadth cpu.data.M cpu.scale z (d i)
  rw [show reserve cpu v z out = _ from balance_move cpu v x.raw δ low (U,D),Nat.add_comm]
  exact Nat.add_le_add_left f _

end Covered

end
end FastLDMI.Global
