import WLMI.ThreadBits.SurveyConga

/-! # Recursive paths of the balanced carry structure -/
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

theorem wipe : clean (tree (Conga.cleanCode (b:=b) J).program) :=
  clean.option rfl rfl (clean.seq (clean.pair rfl (clean.seq rfl D.put)) rfl)

theorem recovery : clean (tree (Conga.recoveryCode (b:=b) J).program) :=
  clean.option rfl rfl (clean.seq rfl D.register)

theorem top : clean (tree (Conga.topCode (b:=b) J).program) :=
  clean.option rfl rfl (clean.seq rfl D.line.best)

theorem pick (k b : ℕ) : clean (tree (Conga.pickCode J k b).program) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact clean.seq (clean.pair (clean.seq rfl D.top) (clean.seq rfl (ih _))) rfl

theorem purge (k b : ℕ) : clean (tree (Conga.purgeCode J k b).program) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact clean.pair (clean.seq rfl D.wipe) (clean.seq rfl (ih _))

theorem send (k b : ℕ) : clean (tree (Conga.sendCode J k b).program) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    exact clean.seq (clean.pair (clean.seq rfl (ih _))
      (clean.table (clean.seq rfl D.recovery))) rfl

theorem batch (k : ℕ) : clean (tree (Conga.batchCode J k).program) :=
  clean.seq (clean.pair (clean.seq rfl (D.send _ _)) rfl) rfl

omit D in
theorem empty (k b : ℕ) : clean (tree (Conga.emptyCode J k b).program) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih => exact clean.pair rfl (ih _)

end Devices
end WLMI.ThreadBits.Scanning
