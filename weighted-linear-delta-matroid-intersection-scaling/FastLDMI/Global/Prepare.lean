import FastLDMI.Global.Consume

/-! # Medium-range preparation and reserve payment -/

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

theorem license_prepare {x z L} :
    (engine cpu).Normal x A₀ b → (cache cpu v).active z x → (cache cpu v).height x ≤ (engine cpu).peak → z.high = false →
    z.cap = some L → 0 < L → ((engine cpu).face x).chart.stopped →
    ∃ out p, (engine cpu).call x (.prepare L) out p ∧
    (engine cpu).views.ok x.tree out ∧ ((engine cpu).face x).Open true ((engine cpu).views.face out) ∧
    (cache cpu v).ready z ⟨x.tree,out⟩ ∧ (cache cpu v).height ⟨x.tree,out⟩ ≤ (cache cpu v).height x ∧ p + (cache cpu v).reserve z ⟨x.tree,out⟩ ≤ (cache cpu v).reserve z x +
      unitCost cpu v k*((engine cpu).data.M * root L + changed ((engine cpu).face x).marks ((engine cpu).views.face out).marks) := by
  intro g c _ low cap pos _
  obtain ⟨s,h⟩ := engine_good g.toGood
  have now : Active cpu v z x.raw := c
  have on := now.low low
  have direction := w.low x.tree x.raw.raw.grid
  obtain ⟨m₀,j,op,p,a,ready,b,e⟩ :=
    Lower.prepare_spec direction s.actual h on.active s.ground.located cap pos
  have norm := (a.funded (by simp [Zone.marked,cap])).normal
  rw [w.size] at norm e
  rw [← s.mounted.1] at op e
  let y := inferFace (output x.raw.raw m₀) x.raw.label (x.raw.label.Open true)
  obtain ⟨st,d,act,lev,marks⟩ :=
    low_output (post:=x.raw.label.Open true) x.raw now s low p
      (fun _ j => ⟨(h.open_cache j).1,(h.open_cache j).2.1.subset⟩) a b norm
  have run : command cpu x.tree x.raw.raw (.prepare L) (output x.raw.raw m₀)
      (4+1+j+1+1+15) := by
    apply chain_of (Action.run (op:=Tail.prepare cpu.cfg cpu.pricer x.raw.raw.digits
      cpu.base cpu.power) (Pulse.join x.raw.raw.mem L) op)
    exact committed _
  refine ⟨⟨output x.raw.raw m₀,y⟩,_,graph x run rfl,st,d,⟨act,fun _ _ => ready⟩,lev,?_⟩
  change m₀.marks = y.marks at marks
  rw [marks] at e
  have z := Nat.add_pos_left (Nat.mul_pos cpu.data.large (Dispatch.root_pos L))
    (changed x.raw.label.marks y.marks)
  have pay := w.low_payment z e
  simp only [cache,reserve,low,Bool.false_eq_true,if_false]
  exact (Nat.add_le_add_right (by omega : 16+(4+1+j+1+1+15) ≤ 128+j) _).trans pay

end Covered

end
end FastLDMI.Global
