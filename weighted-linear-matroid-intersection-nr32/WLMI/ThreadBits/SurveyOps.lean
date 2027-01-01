import WLMI.ThreadBits.SurveyInsert
import WLMI.ThreadBits.SurveyTower

/-! # The complete carry structure under arbitrary choices of red and blue records -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open WLMI.Twin (tree)
variable {K X : Type} [Field K] [DecidableEq K] {n m S h l d k b : ℕ}
    {J : Conga.Device K X d m S h l} {R : Near.Oracle K d b S h l}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000


def cost (S h k : ℕ) := 100*(S+1)*(h+1)*(k+1)

structure Ops (J : Conga.Device K X d m S h l) (k : ℕ)
    (P : Conga.Inserter J k (k+1)) : Prop where
  operation : Easy (tree (Conga.operation J P)) (cost S h k)
  spawn : Easy (tree (Conga.spawn J k).program) h
  lookup : clean (tree (Conga.lookup J k).program)

namespace Devices
variable (D : Devices J)
include D

theorem close : Easy (tree (Conga.closeCode J).program) h :=
  Easy.cases rfl ((Easy.free rfl).mono (Nat.zero_le _))
    (Easy.snd rfl (Easy.snd rfl (Easy.fst (Easy.after rfl D.blue.remove) rfl)))

theorem prepare (k : ℕ) : Easy (tree (Conga.prepareCode J k).program) h :=
  Easy.fst (Easy.after rfl D.close)
    (clean.pair (clean.seq rfl (D.purge _ _)) (clean.seq rfl (D.batch _)))

theorem ops (k : ℕ) (hs : (k+1)*2^k ≤ S) (hh : S ≤ 2^h) :
    Ops J k (Conga.inserter J k (k+1) (by omega) hs hh) := by
  constructor
  · refine (Easy.seq (D.prepare k)
      (Easy.snd rfl (D.insert k _ (by omega) hs hh))).mono ?_
    unfold cost; ring_nf; omega
  · exact Easy.fst (Easy.snd rfl (Easy.snd rfl
      (Easy.fst D.blue.load (clean.seq rfl D.blank)))) (clean.seq rfl (empty _ _))
  · exact clean.seq rfl (D.pick _ _)

end Devices
end WLMI.ThreadBits.Scanning
