import FastLDMI.Global.Top

/-! # Charging the actual upper-band executions -/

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

theorem license_watch {x z} :
    (engine cpu).Normal x A₀ b → (cache cpu v).active z x → (cache cpu v).height x ≤ (engine cpu).peak → z.high = true → 128*(engine cpu).data.M < ((engine cpu).live x).card →
    (∀ i, (((engine cpu).face x).marks i).seen = none) →
    ∃ out p, (engine cpu).call x .watch out p ∧
    (engine cpu).views.ok x.tree out ∧ (engine cpu).views.face out = ((engine cpu).face x).watch univ ∧
    (cache cpu v).active z ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ p + (cache cpu v).reserve z ⟨x.tree,out⟩ ≤ (cache cpu v).reserve z x + unitCost cpu v k*(engine cpu).n := by
  intro g c bnd top live f
  obtain ⟨s,h⟩ := engine_good g.toGood
  have a : Active cpu v z x.raw := c
  have d := a.high top
  obtain ⟨G,C,e,j,ready⟩ := d.table
  obtain ⟨q,t,op,o,pay⟩ := w.major.watch h s.actual.exact (d.base s h) j ready
    (w.heightBound (x:=x) live bnd) live f
  have run : command cpu x.tree x.raw.raw .watch (report x.raw.raw q)
      (3+(4+1+t+1+1+23)) :=
    report_run (op:=cpu.high.watch _) d e op
  have r := stamped_state a top o (h.watch univ) (s.actual.exact.watch _)
  refine ⟨stamped x.raw q (x.raw.label.watch univ),_,graph x run rfl,
    r.1,rfl,r.2.1,?_,?_⟩
  · exact Shift.drop (l:=x.raw.label.chart.live) (l':=x.raw.label.chart.live) o.ordinary.shifts le_rfl
  simp only [cache,reserve,top,if_true]
  rw [e]
  exact w.band_cost w.pos pay

theorem license_batch {x z} :
    (engine cpu).Normal x A₀ b → (cache cpu v).active z x → (cache cpu v).height x ≤ (engine cpu).peak → z.high = true → 128*(engine cpu).data.M < ((engine cpu).live x).card →
    Chart.Seen ((engine cpu).face x).marks ((engine cpu).face x).origin →
    ∃ out p, (engine cpu).call x .batch out p ∧
    (engine cpu).views.ok x.tree out ∧
    (cache cpu v).active z ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ ∃ r,
      Face.Marked (engine cpu).data ((engine cpu).face x) start ((engine cpu).views.face out) r ∧
      p + (cache cpu v).reserve z ⟨x.tree,out⟩ ≤ (cache cpu v).reserve z x + unitCost cpu v k*upper (engine cpu).data.M r := by
  intro g c bnd top live seen
  obtain ⟨s,h⟩ := engine_good g.toGood
  have a : Active cpu v z x.raw := c
  have d := a.high top
  obtain ⟨G,C,e,j,ready⟩ := d.table
  obtain ⟨q,t,y,r,op,steps,o,pay⟩ := w.major.batch h s.actual.exact (d.base s h) j ready
    (w.heightBound (x:=x) live bnd) live seen (observed d seen)
  have run : command cpu x.tree x.raw.raw .batch (report x.raw.raw q)
      (3+(4+1+t+1+1+23)) :=
    report_run (op:=cpu.high.batch _) d e op
  obtain ⟨anchor,sub⟩ := mark_anchor s.actual.exact steps
  obtain ⟨st,act,mount,b⟩ := stamped_state a top o (h.marked seen steps).1 anchor
  have eq : tag cpu x.raw.label (report x.raw.raw q) .batch = y :=
    inferred_clean (A:=x.raw.raw.seed) (B:=x.tree)
      (post:=fun y => ∃ j, Face.Marked cpu.data x.raw.label start y j)
      (report x.raw.raw q) x.raw.label mount b ⟨_,steps⟩ fun _ ⟨_,v⟩ => (h.marked seen v).1
  refine ⟨stamped x.raw q y,_,graph x run eq,st,act,o.ordinary.shifts.drop (card_le_card sub),r,steps,?_⟩
  have pos : 0 < upper cpu.data.M r :=
    Nat.add_pos_left (Nat.mul_pos cpu.data.large (by omega)) _
  simp only [cache,reserve,top,if_true]
  rw [e]
  exact w.band_cost pos pay

end Covered

end
end FastLDMI.Global
