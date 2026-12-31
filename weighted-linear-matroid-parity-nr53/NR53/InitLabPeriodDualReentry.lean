import NR53.InitLabPeriodDualKit
import NR53.InitLabPeriodPacedExchange

/-! Reuse the reentry execution to initialize the same runtime record as the ordinary numerical transition. The saved directory and original board are passed through unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Restitch Ordinary Recovery.Extract Substitute.Pool
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {m n H N d D t rank : ℕ}
  {y : Cabinet F} {z : Depot F} {b : Addr}
namespace Bound

namespace Reentry

def nextDepot (w : Reentry F) : Depot F := (w.depot.1,w.restored.2)

def readyKit (w : Reentry F) : Kit F :=
  Kit.package w.elapsed w.nextDepot w.stock w.saved w.addr w.file.table

theorem emit (a : ι → Reentry F) (g : ∀ i, (a i).Unpacked) :
    Paced F a (fun i => (a i).readyKit.render) (price ∘ a) (delay ∘ a) := by
  have h := Paced.input (F:=F) (T:=price ∘ a) (Q:=delay ∘ a) (a:=a)
  have r := program a g
  have aa := h.fst.snd.fst
  have w := r.fst.fst.snd
  have dep := (w.fst.fst.fst.pair aa.snd.snd).pair w.snd
  have table := h.fst.fst.fst.fst.fst.snd.fst
  have k := (h.snd.fst.snd.snd.pair dep).pair
    (r.fst.fst.fst.pair (r.fst.snd.pair (aa.pair table)))
  exact k.pair (r.snd.snd.fst.pair (r.snd.fst.pair r.snd.snd.snd))

end Reentry
end Bound

end NR53.Branched.Rescan.Period
