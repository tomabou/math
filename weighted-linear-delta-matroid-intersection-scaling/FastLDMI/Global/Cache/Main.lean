import FastLDMI.Global.Cache.Budget
import FastLDMI.Global.Join.Providers

/-! # Uniform profile for the rebuild service -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Cache
open Polar Arbor Unroll Replay Response MM MM.Schur Pulse Redo
noncomputable section
variable {T I W V K : Type} [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq I] [DecidableEq V] [Field K] [DecidableEq K]
  {n k : ℕ} {P Q : Arbor.Input V K} {D : Finset V} {s : Fin k → Event V K}
  {w : Unroll.Path P D s} {e : V ≃ Fin n} {d : Axis V}
  {A : Store V K} {L X : Matrix V V K} {S U B C ε : ℝ} {g : Kernels} {N M u a H : ℕ}

theorem profile (z : Realizes g ε S U B C) :
    Series (rate B C ε) ε :=
  ((Series.ceiling z.schur.pos.le z.positive.le).factor 2 |>.initial 1525).together
    (((Series.ceiling z.menu.pos.le z.positive.le).factor 2 |>.initial 100).factor 3)

end
end FastLDMI.Global.Cache
