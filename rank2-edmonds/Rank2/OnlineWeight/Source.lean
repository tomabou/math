import Rank2.OnlineWeight.Loop
import Rank2.OnlinePrime.Entry

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineWeight
open Online Internal _root_.Rank2.Prime
open _root_.Rank2.Prime.Weight BoolMM OnlinePrime
variable {d m : ℕ} {A B : Wire}


structure Scheme where
  b : UniformMM.Config
  k : ℕ
  g : ℕ
  labels : 2 ≤ k
  guard : 2 ≤ g

namespace Scheme
open Numeric.Flash
variable (S : Scheme) (d : ℕ) (o : Fin m)

noncomputable def input : Supply d m :=
  let L := OnlineBool.library S.b S.k d m
  ⟨o,L,fun r => Weight.run (cutoff m) (root m) o L r,
    OnlineFast.avoidRows S.g d (count m) 7⟩

def tools : Tools d m where
  o := o
  base := Guard.wrap (S.input d o)
  multiply := by
    rw [Guard.spec_wrap]
    exact (OnlineBool.productEC S.b m (by decide : 4096 ≤ budget)).up (by decide)
  probe := by
    rw [Guard.spec_wrap]
    exact fun i => OnlineBool.probeEC S.b S.labels d i (by decide)
  weight := by
    rw [Guard.spec_wrap]
    exact fun r => runEC S.b S.labels d o r
  choose := by
    rw [Guard.spec_wrap]
    exact (OnlineFast.avoidRun S.guard d (count m) 7 (by decide : 1024 ≤ budget)).up (by decide)

theorem exactTools : (S.tools d o).input = S.input d o := by
  unfold Tools.input tools
  simp only [Guard.spec_wrap]
  rfl

noncomputable def solve (need : Bool) : Cut.PrimeSolver d m :=
  decision need (S.input d o)

def solverEC (need : Bool) : EC (S.solve d o need) budget 512 :=
  (enterEC (S.tools d o) need).adjust (congrArg (decision need) (S.exactTools d o))

end Scheme

end Rank2.OnlineWeight

