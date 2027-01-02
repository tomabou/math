import NR15.Flag.LaceScan
import NR15.Flag.BeamRest
/-! Preparing a pale arm without reading the entire incoming column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}

variable {N K : ℕ} {s : Fin N → ℤ} {c : Bool}
    {D : Mem (Sluice.Entry F)} {uid : Fin N → ℕ} {Z : ℕ → Beam.Surface F N}
    {J : ℕ → Fin N} {Ψ : ℕ → Module.Dual F (Fin N → F)} {x : Source F}

open Ordered


variable {a b : Fin N} {M : Mem ℕ} {g : Pale.Batch.Fix F}
    {X Y : ℕ → Beam.Surface F N}
namespace View
local notation "W" => Beam.fill Y (X n) n
variable (y : View s uid n D (Beam.fill Y (X n) n) J o K r x Ψ)
    (series : Beam.Series s uid n D X Y J)
include y series

theorem dorm_read (h : t < depth x.1.1) (q : j ∈ Tile.names (cols x.1.1))
    (p : a ∈ (Y (o+t)).dom) (w : a ∉ (X (o+t)).dom)
    (c₀ : Beam.want s x.1.2.1 a) :
    lower (page x) j (uid a) = Beam.probe s x.1.2.1 (Ψ j) ((Y (o+t)).atRow a) := by
  have l : o+t < n := lt_of_lt_of_le (Nat.add_lt_add_left h _) y.window.enough
  have e := series.dormant (Nat.le_add_right o t) l w p
  rw [← e]
  apply y.origin q _ c₀
  rw [series.final_size (by omega : o ≤ n),← series.final_size l.le]
  exact (series.source l).1 p

theorem paired (h : t < depth x.1.1) (q : j ∈ Tile.names (cols x.1.1))
    (w : i ∈ Tile.names x.2.1) (p : x.2.2 i = pair M (D (o+t)) g)
    (s₀ : M g.2.1 = uid a) (s₁ : M g.2.2 = uid b)
    (pa : a ∈ (Y (o+t)).dom) (wa : a ∉ (X (o+t)).dom) (ca : Beam.want s x.1.2.1 a)
    (pb : b ∈ (Y (o+t)).dom) (wb : b ∉ (X (o+t)).dom) (cb : Beam.want s x.1.2.1 b) :
    setup (page x) j i = Beam.probe s x.1.2.1 (Ψ j)
      (g.1.1 • (X (o+t+1)).atRow b - g.1.2 • (X (o+t+1)).atRow a) := by
  have l : o+t < n := lt_of_lt_of_le (Nat.add_lt_add_left h _) y.window.enough
  rw [setup_on (v:=page x) q w]
  change eval (x.2.2 i) (lower (page x) j) ((page x).2.2 j) = _
  rw [p]
  apply eval_pair (series.phase _ l) pa pb s₀ s₁
    (y.dorm_read series h q pa wa ca) (y.dorm_read series h q pb wb cb)
  have u : label x.1.1 t = (D (o+t)).2.2.1 :=
    congrArg (fun e => e.2.2.1) (y.window.same _ h)
  rw [← u,y.pin h q,← ((series.source l).2 _ (series.phase _ l).hub).2]

end View
end NR15.Flag.Aux.Lace
