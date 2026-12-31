import Rank2.Device.Interface
import Rank2.Device.Batch.Table
import Rank2.OnlineLocal.Assemble

/-! Assemble the warm stage, the two selected inverses, and a single
use of the chart-merging code. Only the input of the warm compiler
and finite integer tables are passed in the kit. -/
set_option autoImplicit false
namespace Rank2.Device.Batch
open Online
variable {X : Type}

structure Kit (X : Type) where
  warm : X
  solve : UniformMM.Config
  merge : Table

namespace Kit

def target (mk : X → Trial) (x : Kit X) : Guard OnlineLocal.Border.ToolsPlan :=
  Guard.wrap (OnlineLocal.Border.assemble x.solve (mk x.warm).f.spec x.merge.target.spec)

theorem target_eq (mk : X → Trial) (x : Kit X) :
    (target mk x).spec =
      OnlineLocal.Border.assemble x.solve (mk x.warm).f.spec x.merge.target.spec :=
  Guard.spec_wrap _

@[noinline,nospecialize] def evaluate (w : Trial) (B : UniformMM.Config) (t : Table) :
    OnlineLocal.Border.Executes
      (OnlineLocal.Border.assemble B w.f.spec t.target.spec) (w.c+w.a+16384) (w.a+128+36) :=
  OnlineLocal.Border.evaluation B w.run t.execute

end Kit

@[noinline,nospecialize] def border (mk : X → Trial) (x : Kit X) : Boundary where
  f := x.target mk
  c := (mk x.warm).c+(mk x.warm).a+16384
  a := (mk x.warm).a+128+36
  run := by
    rw [Kit.target_eq]
    exact Kit.evaluate (mk x.warm) x.solve x.merge

theorem borders {mk : X → Trial} (h : Restarts mk) : Borders (border mk) := by
  obtain ⟨x,hx⟩ := h (1/2) (by norm_num)
  obtain ⟨z,hz⟩ := Table.admits (by norm_num : 0 < (3:ℝ)/4)
  have hm : UniformMM.Speed 1 1 1 3 := by
    rw [show (3:ℝ) = 9/4+3/4 by ring]
    exact UniformMM.square (by norm_num)
  obtain ⟨B,G,_,hB⟩ := hm
  obtain ⟨D,hD,hs⟩ := UniformElim.of_square (by norm_num) hB
  refine ⟨⟨x,B,z⟩,?_⟩
  change OnlineLocal.Border.Rated (Kit.target mk _).spec
  rw [Kit.target_eq]
  exact OnlineLocal.Border.certified hD hs hx hz

end Rank2.Device.Batch
