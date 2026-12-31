import Rank2.OnlineInner.Orders

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Cut.Scc
variable {m d k L c a b : ℕ} {A B : Wire}


/-! The only mask literals in the traversal are the full interval,
a single root and its complement. No decision procedure on sets is
called by the evaluator. -/

abbrev sweepCap := 2097152

@[macro_inline] def masksEC {s : Set (Fin m)} (v : Fin m → Bool)
    (hv : ∀ i, v i = true ↔ i ∈ s) : EC (Cut.emit A s) sweepCap 2 :=
  EC.tab (fun i => (EC.flag (v i)).adjust (congrArg Code.flag
    (Bool.eq_iff_iff.mpr ((hv i).trans (mem_included s i).symm))))
    (by apply of_decide_eq_true; rfl)

def allEC (m : ℕ) : EC (Cut.emit A (Set.univ : Set (Fin m))) sweepCap 2 :=
  masksEC (fun _ => true) (by simp)

def startEC (o : Fin m) : EC (Cut.begin A o) sweepCap 16 := by
  have l : EC (Cut.emit (World A m) ({o}ᶜ)) sweepCap 2 :=
    masksEC (fun i => decide (i ≠ o)) (by simp)
  have r : EC (Cut.emit (World A m) {o}) sweepCap 2 :=
    masksEC (fun i => decide (i = o)) (by simp)
  unfold Cut.begin
  exact (EC.arg.pair ((EC.addr o).pair (l.pair r))).up (by decide)

namespace DFS
def forwardEC (o : Fin m) : ∀ n, EC (Scc.forward o n) sweepCap 16 :=
  descend (P:=fun n => EC (Scc.forward o n) sweepCap 16)
    (fun _ => by rw [Scc.forward];emit_ec)
    (fun n ih => by
      rw [Scc.forward]
      exact keepStep (ih ()) ((beforeEC o).keep ((nextEC o).keep (stepEC m n)))
        (suffix_floor (suffix_floor test_floor)))

def backwardEC (o : Fin m) : ∀ n, EC (backwards o n) sweepCap 16 :=
  descend (P:=fun n => EC (backwards o n) sweepCap 16)
    (fun _ => by rw [backwards];emit_ec [@allEC])
    (fun n ih => by
      rw [backwards]
      exact keepStep (ih ()) ((favEC o).keep (extendEC m)) (suffix_floor test_floor))

def labelEC (o : Fin m) : EC (labeler o) sweepCap 64 := by
  emit_ec [@forwardEC,@backwardEC]

end DFS

end Rank2.OnlineInner
