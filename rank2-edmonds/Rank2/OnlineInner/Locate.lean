import Rank2.OnlineInner.Initial
import Rank2.OnlineInner.Corner

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Tickets

@[macro_inline] def forkECRaw (S : Supply) (d : ℕ) (o : Fin m) (u : Bool) :
    EC (Panel.forkF .arg o (OnlineBool.library S.bit S.radix d m) u) permit 512 := by
  emit_ec [@libFind,BoxRuns.inspectEC]

@[noinline,nospecialize] def forkECEval (S : Supply) (d : ℕ) (o : Fin m) (u : Bool)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Panel.Data d m) K) :=
  (forkECRaw S d o u).run h x

@[noinline,nospecialize] def forkEC (S : Supply) (d : ℕ) (o : Fin m) (u : Bool) :
    EC (Panel.forkF .arg o (OnlineBool.library S.bit S.radix d m) u) permit 512 where
  run h x := forkECEval S d o u h x
  ok := fun h _ _ hx => (forkECRaw S d o u).ok h hx
  same := fun h z x => (forkECRaw S d o u).same h z x

@[macro_inline] def locateECRaw (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.locate o (OnlineBool.library S.bit S.radix d m)) permit 8192 := by
  emit_ec [@forkEC,@fourEC,@rectangleEC]

@[noinline,nospecialize] def locateECEval (S : Supply) (d : ℕ) (o : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Panel.Data d m) K) :=
  (locateECRaw S d o).run h x

@[noinline,nospecialize] def locateEC (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.locate o (OnlineBool.library S.bit S.radix d m)) permit 8192 where
  run h x := locateECEval S d o h x
  ok := fun h _ _ hx => (locateECRaw S d o).ok h hx
  same := fun h z x => (locateECRaw S d o).same h z x

end Tickets

end Rank2.OnlineInner
