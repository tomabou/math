import WLMI.ColorHeight.TimePortal
import WLMI.ColorHeight.TimeSpine
import WLMI.Scaling.WarmPublish

/-! # An all-tape clock for the warm-start inner call -/
noncomputable section
namespace WLMI.ThreadBits.Digits.WarmTime
open Model LV Spine
variable {K : Type} [Field K] [DecidableEq K] {n r d h l k N a t b : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def before (n r h l k N : ℕ) :=
  readyTime n r + PortalTime.run n (width n r) h l k N + 3 + 2

def after (n r h l u : ℕ) := 2+(branchFee n r+SpineTime.phase u h l r n)+1+100

def turn (n r h l k N u : ℕ) := before n r h l k N+after n r h l u+7

def rounds (n r h l k N u : ℕ) := 4+(n+1)*(doneTestTime n+turn n r h l k N u+40)

def digit (n r h l k N u : ℕ) := 500+4000000000*(n+n)*n+rounds n r h l k N u+3+160

def pass (n r h l k N u t a b : ℕ) :=
  100+6000*(t+a)+Copanel.setFee n r t a b+digit n r h l k N u+3

variable (G : Three.Gear n N h k) (J : Spine.Kit K n h) (M : Spine.Motor K n r h l)

theorem before_ticks :
    JetTicks (Spine.before G J r l) (before n r h l k N) :=
  JetTicks.carry (JetTicks.input (readyCode ⟨0,J.pos⟩) (PortalTime.run_ticks G))

theorem after_ticks : JetTicks (Spine.after J M) (after n r h l M.rate) :=
  Ticks.seq (Ticks.pair Ticks.atom
    (Ticks.seq (Ticks.build (branchCode ⟨0,J.pos⟩)) (SpineTime.phase_ticks J M)))
    (Ticks.build outputCode)

theorem turn_ticks : JetTicks (Spine.turn G J M) (turn n r h l k N M.rate) :=
  JetTicks.link (before_ticks G J) (after_ticks J M)

theorem rounds_ticks :
    JetTicks (Spine.rounds G J M (n+1)) (rounds n r h l k N M.rate) :=
  JetTicks.iterate doneTestCode (turn_ticks G J M) (n+1)

theorem digit_ticks : JetTicks (Spine.digit G J M) (digit n r h l k N M.rate) :=
  JetTicks.post exitCode (JetTicks.input (Spine.begin J.pos) (rounds_ticks G J M))

theorem clock (Q : Copanel.Select K n r t) (T : Skin.Kit K n r a) (B : MM.Product K n n r b) :
    JetTicks (Copanel.pass Q T B G J M) (pass n r h l k N M.rate t a b) :=
  JetTicks.input (Copanel.arrange Q T B) (digit_ticks G J M)

end WLMI.ThreadBits.Digits.WarmTime
