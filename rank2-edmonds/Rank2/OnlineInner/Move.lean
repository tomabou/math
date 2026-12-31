import Rank2.OnlineInner.Address
import Rank2.OnlineInner.Grid
import Rank2.OnlineInner.Blocks

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Star Internal.Star.Board BoxRuns
variable {m d k L c a b : ℕ} {A B : Wire}


namespace Pulse
open Internal.Star.Radar

@[noinline,nospecialize] def group (d L : ℕ) (u : Star.Query m) (i : Fin 4) :
    EC (Star.Plan.fourAt (scheme .fst) u.2 i : SiteAddr (Select d m L) m) permit 0 := by
  emit_ec [@Names.quartet]

@[noinline,nospecialize] def slot (d L : ℕ) (u : Star.Query m) (j : Fin 4) :
    EC (Star.Plan.look (scheme .fst) u j : SiteAddr (Select d m L) m) permit 0 := by
  unfold Star.Plan.look
  split
  · exact group d L u j
  · exact fourEC (group d L u 1) (group d L u 0) (group d L u 3) (group d L u 2) j

@[noinline,nospecialize] def axis (d L : ℕ) (u : Star.Query m) (i : Fin 5) :
    EC (Star.Plan.fiveAt (scheme .fst) pickY u i : SiteAddr (Select d m L) m) permit 8 := by
  emit_ec [@slot,@fiveEC]

@[noinline,nospecialize] def payload (u : Star.Query m) :
    EC (Radar.input (desk .fst pickY) (Star.Plan.fiveAt (scheme .fst) pickY u) :
      Code (Select d m L) Flash.Data) permit 128 := by
  emit_ec [@axis,@Blocks.left,normEC,guideEC]

def initial (d m L : ℕ) :
    EC (Radar.rawInput (desk .fst pickY) : Code (Select d m L) Raw) permit 32 := by
  emit_ec [@Blocks.left,@Blocks.right]

def entry (d L : ℕ) (i : Sample m) :
    EC (Radar.one (desk .fst pickY) (scheme .fst) i :
      Code (Select d m L) (Point (Radar.degree+1))) permit 192 := by
  rcases i with ⟨q,t⟩|j
  · exact ((payload q).seq (probeEC t)).up (by decide)
  · exact ((initial d m L).seq (baseEC j)).up (by decide)

def chooseEC (S : Supply) (d m L : ℕ) :
    EC (Radar.choose (desk .fst pickY) (scheme .fst) (grid .fst) (S.kit d m L).avoid :
      Code (Select d m L) Scalar) permit 576 := by
  emit_ec [@entry,@avoidEC]

def changeEC (i : Fin L) (r : Fin m) :
    EC (Board.append (d:=d) i r) permit 192 := by
  emit_ec [@appendEC]

def commitEC (i : Fin L) : EC (Board.commit (d:=d) (m:=m) i) permit 16 := by
  emit_ec [@EC.scan,@changeEC]

def invokeEC (S : Supply) (d m : ℕ) (i : Fin L) :
    EC (invoke (S.kit d m L).avoid i) permit 640 := by
  emit_ec [chooseEC,@commitEC]

def acceptEC (S : Supply) (d : ℕ) (i : Fin L) (u : Bool) (l : Fin m) :
    EC (Board.accept (S.kit d m L).avoid i u l) permit 64 := by
  emit_ec [@invokeEC]

end Pulse

end Rank2.OnlineInner
