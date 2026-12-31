import Rank2.OnlineInner.Move
import Rank2.OnlineInner.Stride

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Names

@[macro_inline] def rawReply (S : Supply) (d : ℕ) (i : Fin L) (u : Bool)
    (l : Fin m) (P : Guard (Tail d m L)) (e : Unit → EC P.spec permit 16384) :
    EC (Board.turn (S.kit d m L).avoid i u l P.spec) permit 32 := by
  emit_ec [@chooseEC,@Pulse.acceptEC,e (),@Blocks.left,@Blocks.reader,BoxRuns.inspectEC,@fourEC]

@[noinline,nospecialize] def replyRun (S : Supply) (d : ℕ) (i : Fin L) (u : Bool)
    (l : Fin m) (P : Guard (Tail d m L)) (e : Unit → EC P.spec permit 16384)
    {K : Type} [Field K] [DecidableEq K] (b : K → ℕ) (x : Online.Storage (Buffer d m L) K) :=
  (rawReply S d i u l P e).run b x

@[noinline,nospecialize] def turnEC (S : Supply) (d : ℕ) (i : Fin L) (u : Bool)
    (l : Fin m) (P : Guard (Tail d m L)) (e : Unit → EC P.spec permit 16384) :
    EC (Board.turn (S.kit d m L).avoid i u l P.spec) permit 32 where
  run b x := replyRun S d i u l P e b x
  ok := fun b _ _ hx => (rawReply S d i u l P e).ok b hx
  same := fun b z x => (rawReply S d i u l P e).same b z x

end Names

end Rank2.OnlineInner
