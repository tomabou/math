import WLMI.ThreadBits.Equipment

/-! # The arguments of the last two calls in a factored loop -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

open Model.Build

def restoreHead (T : Split.Tools K n r l P k J g t b) :
    Jet K (Split.Both K n r l × Memo n) ((Split.Both K n r l × Memo n) × Memo n) :=
  (T.sew.input (pair (atom .fst).proj₂ (atom .snd))).carry

def lastInput (T : Split.Tools K n r l P k J g t b) (p : Skin.Call K n r l) :
    Jet K (Split.Pending K n r l) (Split.Kept K n r l × Memo n) :=
  (p.input Split.offerToCode).carry.applyB (Split.lastCodeD T)

mirror_code WLMI.ThreadBits.restoreHead
mirror_code WLMI.ThreadBits.lastInput

end WLMI.ThreadBits
