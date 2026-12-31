import Rank2.Supply.Pack

/-! Uniform scalar bounds. They do not depend on the length of the
path taken through the control tree. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Improve
open Polynomial History
variable {d n p m k w h q b t E j : ℕ} {δ ε : ℝ}

variable {c : Pack} {a : Gear d m k} {l : ℕ}


namespace Pack

def input (c : Pack) (m h : ℕ) := Keys.bump c.labels (2*m) h

def raw (c : Pack) (d m k h : ℕ) :=
  c.input m h + c.ledger.eval (c.input m h+d+slots k)

def rowH (c : Pack) (d m k h : ℕ) :=
  c.raw d m k h + Flat.cap m (c.raw d m k h)

def readH (c : Pack) (d q b : ℕ) :=
  b + c.query.eval (b+d+q)

def indexH (c : Pack) (d q b : ℕ) :=
  c.readH d q b + Lens.colH b

def roundH (c : Pack) (d m k b : ℕ) :=
  Lens.pointH c.point c.align d (k^2) c.G b +
    Keys.bump c.labels (2*m) (c.indexH d (k^2) b) +
    Keys.Tree.checkH (c.indexH d (k^2) b) + Sweep.collideH m k b

def loopH (c : Pack) (d m k h : ℕ) :=
  c.roundH d m k (c.rowH d m k h) +
    priceH m (c.input m h) (c.raw d m k h) + Lens.endH (c.raw d m k h)

def peak (c : Pack) (d m k h : ℕ) :=
  c.loopH d m k h + Verify.concludeH c.point c.align d (slots k) c.G h (c.readH d (slots k) h)

def r₁ (c : Pack) (d m k w b : ℕ) : Round.Rates :=
  ⟨c.read,c.amount (k^2),w,b,c.indexH d (k^2) b,c.roundH d m k b⟩

def r₂ (c : Pack) (δ : ℝ) (d m k w h : ℕ) : Cycle.Rates :=
  ⟨c.r₁ d m k w (c.rowH d m k h),c.update,δ,c.input m h,c.raw d m k h,c.loopH d m k h⟩

def rates (c : Pack) (δ : ℝ) (d m k w h : ℕ) : Rates :=
  ⟨c.r₂ δ d m k w h,c.read,c.amount (slots k),c.readH d (slots k) h,c.peak d m k h⟩

theorem readH_fits (c : Pack) (d q b : ℕ) : Lens.Fits c.query d q b (c.readH d q b) :=
  max_le (Nat.le_add_right ..) (Nat.le_add_left ..)

end Pack

end Rank2.Local.Improve

