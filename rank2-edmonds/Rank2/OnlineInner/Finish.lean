import Rank2.OnlineInner.Blocks
import Rank2.OnlineInner.Locate
import Rank2.OnlineInner.Wedge

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Tickets

@[macro_inline] def finishECRaw (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.finish o (OnlineBool.library S.bit S.radix d m)) permit 1024 := by
  emit_ec [@scanEC,@fourEC,@locateEC,@EC.scan,@badEC]

@[noinline,nospecialize] def finishECEval (S : Supply) (d : ℕ) (o : Fin m)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Panel.Data d m) K) :=
  (finishECRaw S d o).run h x

@[noinline,nospecialize] def finishEC (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.finish o (OnlineBool.library S.bit S.radix d m)) permit 1024 where
  run h x := finishECEval S d o h x
  ok := fun h _ _ hx => (finishECRaw S d o).ok h hx
  same := fun h z x => (finishECRaw S d o).same h z x

def fillEC (d m L : ℕ) : EC (Board.fill d m L) permit 128 := by
  emit_ec [@Blocks.reader]

def closeEC (S : Supply) (d L : ℕ) (o : Fin m) :
    EC (Board.close L o (S.kit d m L).library) permit 16384 := by
  change EC (Board.close L o (OnlineBool.library S.bit S.radix d m)) _ _
  emit_ec [@finishEC,@fillEC]

end Tickets

end Rank2.OnlineInner
