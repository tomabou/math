import FastLDMI.Global.Maximum

/-! # Shared correctness argument for observations and high batches -/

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

omit w in
theorem mark_anchor {data : Data T I} {c : Cap} {r : Report}
    (a : Panel.Anchor A y) (e : Face.Marked data y c y' r) :
    Panel.Anchor A y' ∧ y'.chart.live ⊆ y.chart.live := by
  induction e with
  | finish | failed => exact ⟨a,Subset.rfl⟩
  | more step _ _ _ _ _ _ ih =>
    have j := ih (a.step step)
    exact ⟨j.1,j.2.trans sdiff_subset⟩

omit w in
theorem observed (q : Upper p s) (a : Chart.Seen s.label.marks s.label.origin) :
    Strict s.label := by
  rcases q.marked with f|h
  · intro e _
    exact eq_empty_of_forall_notMem fun i _ =>
      False.elim (by have := (f i).symm.trans (a i); contradiction)
  exact h

omit w in
def stamped (s : Labeled T I K W) (z : Packet T I K) (y : Face T I K) :
    Labeled T I K W := ⟨report s.raw z,y⟩

omit w in
theorem stamped_state {q : Packet T I K}
    (a : Active p v z s) (g : z.high = true)
    (o : p.high.Output p.data.M B s.raw.grid s.raw.mem.snap.tree y q)
    (u : Numeric.Valid s.raw.seed s.raw.digits B y)
    (h : Panel.Anchor s.raw.seed y) :
    Stored B (stamped s q y) ∧ Active p v z (stamped s q y) ∧
      Mounted s.raw.seed s.raw.digits y q.1 ∧ Clean q.1.snap := by
  have w := o.ordinary
  have b : Mounted s.raw.seed s.raw.digits y q.1 := by
    change Mounted s.raw.seed s.raw.digits y q.band.1
    rw [w.exposed]
    exact ⟨rfl,Panel.start h u w.base.ordinary⟩
  have t : Upper p (stamped s q y) :=
    ⟨w.exposed,⟨q.2.1.1,q.2.2,congrArg (fun Z => some ((q.2.1.1,Z),q.2.2)) w.current,w.table,o.cache⟩,w.base.clipped,.inr w.strict⟩
  exact ⟨⟨b,u.signs,w.base.grid,w.base.located⟩,
    ⟨a.phase,fun _ => t,by simp [g]⟩,b,t.clean⟩

theorem band_cost {l j e f : ℕ} (positive : 0 < l) (z : j+e ≤ f+k.high*l) :
    16+(3+(4+1+j+1+1+23)) + e ≤ f+unitCost cpu v k*l := by
  have := w.parts positive
  omega

omit w in
theorem report_run {s : Labeled T I K W} {op : Scaling.Task (Packet T I K) (Packet T I K)}
    {q : Packet T I K} (a : Upper p s)
    {C : Cargo T I K} (e : s.raw.extra = some ((G,s.label.chart.mat),C))
    (v₀ : op (packet s.label s.raw.mem.snap.tree G C)
      q d) :
    storeBand op s.raw (report s.raw q) (3+(4+1+d+1+1+23)) := by
  apply storeBand_run e
  rw [a.exposed]
  exact v₀

end Covered

end
end FastLDMI.Global
