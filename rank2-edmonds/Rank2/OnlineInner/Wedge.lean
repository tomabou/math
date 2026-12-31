import Rank2.OnlineInner.Ticket

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Tickets

def valueEC (d : ℕ) (r : Panel.Part) (i j : Fin m) :
    EC (Panel.valueF (.arg : Code (Panel.Data d m) _) r i j) permit 16 := by
  emit_ec


@[macro_inline] def clashECRaw (S : Supply) (d : ℕ) (o : Fin m) (r : Panel.Part) :
    EC (Panel.clashF .arg o (OnlineBool.library S.bit S.radix d m) r) permit 8192 := by
  unfold Panel.clashF Scout.probe
  refine ((EC.seq (a:=512) ?_ (askEC S d o))).up (by decide)
  emit_ec [BoxRuns.inspectEC,@valueEC]

@[noinline,nospecialize] def clashECEval (S : Supply) (d : ℕ) (o : Fin m) (r : Panel.Part)
    {K : Type} [Field K] [DecidableEq K] (h : K → ℕ) (x : Online.Storage (Panel.Data d m) K) :=
  (clashECRaw S d o r).run h x

@[noinline,nospecialize] def clashEC (S : Supply) (d : ℕ) (o : Fin m) (r : Panel.Part) :
    EC (Panel.clashF .arg o (OnlineBool.library S.bit S.radix d m) r) permit 8192 where
  run h x := clashECEval S d o r h x
  ok := fun h _ _ hx => (clashECRaw S d o r).ok h hx
  same := fun h z x => (clashECRaw S d o r).same h z x

def scanEC (S : Supply) (d : ℕ) (o : Fin m) :
    EC (Panel.scan .arg o (OnlineBool.library S.bit S.radix d m)) permit 128 := by
  emit_ec [@EC.scan,@clashEC]

end Tickets

end Rank2.OnlineInner
