import Rank2.OnlineRename.Files
import Rank2.OnlineRename.Row
import Rank2.OnlineRename.Stamp
import Rank2.OnlineRename.Extend

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRename
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest OnlineFrame OnlineStrips
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {s : Lane m p} {Y : Memory m p}
    {e : I → Line m} {r : Registers A s d n} {W : Support m}
    {key : Address I}

variable [Fintype I] [Fintype J] {v : Curtain Y e}

@[macro_inline] def transfer (q : J ≃ I) (u : OnlineStrips.Ready v) :
    OnlineStrips.Ready (Rename.cover q v) where
  cover := ⟨fun r => stamp q (u.cover.stamp r),u.cover.cell⟩
  rows := fun i => row (v:=v) q (u.rows i)
  headers := fun i => header q (u.headers i)

@[macro_inline] def ready (i : Indexed I key) (u : OnlineStrips.Ready v) :
    OnlineStrips.Ready (Rename.cover (@Rename.order I _ key) v) := by
  rw [← (indexOrder i).2]
  exact transfer (indexOrder i).val u

@[noinline,nospecialize] def stage (g : Guard (Lane m p))
    (i : Indexed g.spec.I g.spec.keyI) (u : OnlineStrips.Ready g.spec.cover) :
    OnlineStrips.Ready (Rename.lane g.spec).cover :=
  ready i u

@[noinline,nospecialize] def adapt (g : Guard (Lane m p))
    (i : Indexed g.spec.I g.spec.keyI) (j : Indexed g.spec.J g.spec.keyJ)
    (z : Guard (Registers A g.spec d n))
    (v : Inspect.Files z.spec c a) (hc : a+2 ≤ c) :
    Inspect.Files (Rename.registers z.spec) c (a+8) := files i j v hc

end Rank2.OnlineRename

