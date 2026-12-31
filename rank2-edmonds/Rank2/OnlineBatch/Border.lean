import Rank2.OnlineBatch.Bundle
import Rank2.OnlineBatch.Test

/-! A compilation boundary around the per-obstruction scan. The
logical bordered tools are erased before executing the list recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace Rank2.Online.Batch.Border
open Reach OnlineLocal.Border
variable {m d c a b : ℕ} {J : Type} [Fintype J] [Address J] {e : Tools d m}

@[macro_inline] def scanLoopRaw (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (l : List (Place m J)) (hc : a+b+256 ≤ c) :
    EC (Internal.Frag.seekList (Reach.test e) (Reach.trial e) (fallback d m J) l) c 7 :=
  OnlineLocal.Border.scan (e:=e) v s l hc

set_option maxHeartbeats 800000 in
@[noinline, nospecialize] def scanLoopExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (l : List (Place m J)) (hc : a+b+256 ≤ c)
    (height : K → ℕ) (data : Storage (Question d m J) K) :=
  (scanLoopRaw v s l hc).run height data

@[noinline, nospecialize] def scanLoopJob (guarded : Guard (Tools d m))
    (v : EC (resolve guarded.spec.search guarded.spec.piv guarded.spec.align) c a)
    (s : EC guarded.spec.solve c b) (l : List (Place m J)) (hc : a+b+256 ≤ c) :
    EC (Internal.Frag.seekList (Reach.test guarded.spec) (Reach.trial guarded.spec) (fallback d m J) l) c 7 :=
  { run := fun height data => scanLoopExec guarded v s l hc height data
    ok := (scanLoopRaw v s l hc).ok
    same := (scanLoopRaw v s l hc).same }

@[macro_inline] def scanLoop (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (l : List (Place m J)) (hc : a+b+256 ≤ c) :
    EC (Internal.Frag.seekList (Reach.test e) (Reach.trial e) (fallback d m J) l) c 7 :=
  Guard.call (P:=fun g : Tools d m =>
      EC (resolve g.search g.piv g.align) c a → EC g.solve c b → EC (Internal.Frag.seekList (Reach.test g) (Reach.trial g) (fallback d m J) l) c 7)
    (fun g v s => scanLoopJob g v s l hc)
    (e) v s

end Rank2.Online.Batch.Border
