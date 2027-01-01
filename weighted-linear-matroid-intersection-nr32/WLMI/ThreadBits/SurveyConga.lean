import WLMI.ThreadBits.SurveyOracle
import WLMI.ThreadBits.SurveyQueue

/-! # Mutable books in the carry structure -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open WLMI.Twin (tree)
variable {K X : Type} [Field K] [DecidableEq K] {n m S h l d k b : ℕ}
    {J : Conga.Device K X d m S h l} {R : Near.Oracle K d b S h l}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000


structure Devices (J : Conga.Device K X d m S h l) : Prop where
  blue : Protocol J.blue
  buffer : Buffers.Plain J.A
  line : Fitting.SafeLine J.T

theorem devices (hm : 0 < m) (hs : m ≤ S) (hh : m ≤ 2^h) :
    Devices (Conga.device (K:=K) (X:=X) (d:=d) (l:=l) hm hs hh) :=
  ⟨oracle hm hs hh,Buffers.balanced _ hm hh,Fitting.selector _ hm hh⟩

namespace Devices
variable (D : Devices J)
include D

theorem blank : clean (tree (Conga.blank J).program) :=
  clean.pair (clean.seq rfl D.buffer.make) (clean.seq rfl D.line.make)

theorem set : clean (tree (Conga.setCode J).program) :=
  clean.pair (clean.seq rfl D.buffer.change) (clean.seq rfl D.line.change)

theorem put : clean (tree (Conga.putCellCode J).program) :=
  clean.option rfl rfl (clean.seq rfl D.set)

theorem dispatch : clean (tree (Conga.dispCode J).program) :=
  clean.option (clean.seq rfl D.buffer.peek) rfl rfl

theorem register : clean (tree (Conga.registerCode J).program) :=
  clean.option rfl rfl (clean.seq rfl D.dispatch)

theorem atCode : Easy (tree (Conga.atCode J).program) h :=
  Easy.fst (Easy.after rfl D.blue.remove) (clean.seq rfl D.set)

end Devices

theorem prefer (H : Protocol R) :
    Easy (tree (Conga.prefCode (X:=X) (m:=m) R).program) 0 :=
  Easy.option (Easy.option (Easy.after rfl H.ask) (.free rfl) (.free rfl)) (.free rfl) (.free rfl)

end WLMI.ThreadBits.Scanning
