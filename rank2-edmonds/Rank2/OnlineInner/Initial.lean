import Rank2.OnlineInner.Ticket
import Rank2.Internal.Initial

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Tickets

def libFind (S : Supply) (d : ℕ) (o : Fin m) :
    EC (BoolMM.find o (OnlineBool.library S.bit S.radix d m).multiply) permit 128 :=
  findEC S o

@[macro_inline] def secondECRaw (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.second o (OnlineBool.library S.bit S.radix d m)) permit 64 := by
  emit_ec [@EC.scan,@sevenEC,BoxRuns.inspectEC,@libFind,@doneEC,@tintEC]

@[noinline,nospecialize] def secondECEval (S : Supply) (d : ℕ) (o : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Panel.Half d m) K) :=
  (secondECRaw S d o).run h x

@[noinline,nospecialize] def secondEC (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.second o (OnlineBool.library S.bit S.radix d m)) permit 64 where
  run h x := secondECEval S d o h x
  ok := fun h _ _ hx => (secondECRaw S d o).ok h hx
  same := fun h z x => (secondECRaw S d o).same h z x

@[macro_inline] def initialECRaw (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.initial o (OnlineBool.library S.bit S.radix d m)) permit 128 := by
  emit_ec [@EC.scan,@stopEC,@badEC,@doneEC,@tintEC,@secondEC]

@[noinline,nospecialize] def initialECEval (S : Supply) (d : ℕ) (o : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Panel.Data d m) K) :=
  (initialECRaw S d o).run h x

@[noinline,nospecialize] def initialEC (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.initial o (OnlineBool.library S.bit S.radix d m)) permit 128 where
  run h x := initialECEval S d o h x
  ok := fun h _ _ hx => (initialECRaw S d o).ok h hx
  same := fun h z x => (initialECRaw S d o).same h z x

end Tickets

end Rank2.OnlineInner
