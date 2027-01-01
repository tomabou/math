import WLMI.ThreadBits.SurveyConga

/-! # Insertion carries rebuild only the first newly occupied level -/
noncomputable section
namespace WLMI.ThreadBits.Scanning
open WLMI.Twin (tree)
variable {K X : Type} [Field K] [DecidableEq K] {n m S h l d k b : ℕ}
    {J : Conga.Device K X d m S h l} {R : Near.Oracle K d b S h l}

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

namespace Devices
variable (D : Devices J)
include D

theorem takeBlue (H : Protocol R) :
    Easy (tree (Conga.takeBlueCode J R).program) h := by
  refine (Easy.option (Easy.after rfl D.blue.ask) (.free rfl) (m:=0+h) ?_).mono (by omega)
  apply Easy.seq (k:=0) _ D.atCode
  exact Easy.snd rfl (Easy.snd rfl (Easy.snd rfl
    (Easy.snd rfl (Easy.after rfl (prefer H)))))

theorem red (H : Protocol R) : Easy (tree (Conga.takeRedCode J R).program) h :=
  (Easy.option (.free rfl) (.free rfl) (Easy.after rfl (D.takeBlue H))).mono (by omega)

theorem construct (H : Protocol R) :
    Easy (tree (Conga.constructCode J R).program) (b*h) :=
  Easy.before ((Easy.fold (.free rfl) (Easy.after rfl (D.red H))).mono (by omega)) rfl

theorem make (H : Protocol R) (hb : 0 < b) :
    Easy (tree (Conga.makeCode J R hb).program) (h+b*h) :=
  Easy.seq (Easy.fst (Easy.snd rfl (Easy.snd rfl
    (Easy.after rfl (Easy.after rfl H.load)))) rfl) (D.construct H)

theorem install (H : Protocol R) (hb : 0 < b) (k : ℕ) :
    Easy (tree (Conga.installCode J k b R hb).program) (h+b*h) :=
  Easy.fst (Easy.before (Easy.snd rfl (Easy.after rfl (D.make H hb))) rfl) rfl

theorem insert (k b : ℕ) (hb : 0 < b) (hs : b*2^k ≤ S) (hh : S ≤ 2^h) :
    Easy (tree (Conga.inserter J k b hb hs hh).code) (h+S*h) := by
  induction k generalizing b with
  | zero => exact (Easy.free rfl).mono (Nat.zero_le _)
  | succ k ih =>
    have hl := (Nat.le_mul_of_pos_right b (show 0 < 2^(k+1) by positivity)).trans hs
    have hs' : (b+b)*2^k ≤ S := by rw [pow_succ] at hs; exact le_trans (le_of_eq (by ring)) hs
    apply Easy.cases rfl
    · exact (D.install (oracle hb hl (hl.trans hh)) hb k).mono
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
    · exact Easy.snd rfl (Easy.after rfl (ih _ (by omega) hs'))

end Devices
end WLMI.ThreadBits.Scanning
