import NR15.Wire.Ports

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {e : Meter F X} {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}


/-- Array positions are in upstream-to-downstream order. -/
structure Block (sys : Net F S g) (k : ℕ) (sens : Sensor F X) (core : Kernel F P)
    (driver : Driver P) (J : Zone D X) (s : Front.State F X) (idx : Back.Index F)
    (d : ℕ) (slack : 0 < ε) : Prop where
  a : Socket sys k (Front.robot sens).gear ((Front.robot sens).loc s [])
  hot : Channels sys (k+1) core driver J Batch.warm d slack
  b : Socket sys (k+3) (Back.robot sens).gear ((Back.robot sens).loc (J.cfg,idx,Pass.pack [],0) [])
  fst : Channels sys (k+4) core driver J Batch.left d slack
  snd : Channels sys (k+6) core driver J Batch.right d slack

structure Limits (sys : Net F S g) (sens : Sensor F X) (driver : Driver P)
    (J : Zone D X) (d : ℕ) (ε fee : ℝ) : Prop extends Pricing sys driver J d ε fee where
  speed : (Back.pace sens J.cfg:ℝ) ≤ sys.drift
  one : (Front.maxWait J.cfg.2.1:ℝ)*sys.drift +
    sys.width*((J.cfg.tall:ℝ)+1)+sys.width ≤ sys.price
  two : (Back.maxWait J.cfg:ℝ)*sys.drift +
    sys.width*((J.cfg.tall:ℝ)+1)+sys.width ≤ sys.price

def alpha (J : Zone D X) (B : ℕ) : Rate (Front.State F X) :=
  Front.price J.cfg.2.1 B

def beta (J : Zone D X) (B : ℕ) := Back.rate J.cfg B

def get (core : Kernel F P) (driver : Driver P) (J : Zone D X) :=
  core.loader driver (params J Batch.warm)

def feed (sens : Sensor F X) (core : Kernel F P) (driver : Driver P) (J : Zone D X)
    (B : ℕ) (chan : Channel F Z) :=
  channel J driver (get core driver J) Batch.warm
    (Pass.beneath sens (beta J B) (Batch.stack J driver (get core driver J) chan))

def wrap (sens : Sensor F X) (core : Kernel F P) (driver : Driver P) (J : Zone D X)
    (B : ℕ) (chan : Channel F Z) :=
  Pass.above sens (alpha J B) (feed sens core driver J B chan)

def layer (J : Zone D X) (sens : Sensor F X) (box : Station D Z Y) :=
  Pass.counter J sens (Batch.layer J box)

def build (book : Front.Book R V A sens) (s : Front.State F X) (idx : Back.Index F)
    (y : Y) : Cabinet M sens (Batch.Double Y) :=
  ⟨book,s,Log.none F,idx,∅,∅,∅,y⟩

theorem behavior (z : Batch.Correct J (get core driver J)) (w : Behavior chan box)
    (t : Seen R M.hue J.cfg.total) (sens : Sensor F X) (B : ℕ) :
    Behavior (wrap sens core driver J B chan) (layer J sens box) :=
  Pass.lift_behavior (tariff:=beta J B)
    ⟨Batch.handling z w driver,Batch.cache z (stage_laws (Batch.handling z w driver).laws) driver,t⟩ _

theorem amount (J : Zone D X) : 0 < J.cfg.amt := by
  rw [J.scale];exact M.valid

theorem Block.frontCover (v : Block sys k sens core driver J front table d slack)
    (e : Limits sys sens driver J d ε fee) (q : 0 < k) (f : front.1 = J.cfg.2.1) :
    Covers sys k ((Front.robot sens).action (alpha J sys.width).ok (alpha J sys.width).cap
      (alpha J sys.width).batch (alpha J sys.width).fee) ((Front.robot sens).loc front []) := by
  have h : ((J.cfg.amt * Front.pace sens J.cfg.2.1 : ℕ):ℝ) ≤ sys.drift :=
    le_trans (Nat.cast_le.mpr (le_max_left _ J.cfg.speed)) e.speed
  have t := Front.sound (mode:=J.cfg.2.1) sens (amount J) h q e.pos e.one
  exact v.a.cover f t

theorem Block.backCover (v : Block sys k sens core driver J front table d slack)
    (e : Limits sys sens driver J d ε fee) :
    Covers sys (k+3) ((Back.robot sens).action (beta J sys.width).ok (beta J sys.width).cap
      (beta J sys.width).batch (beta J sys.width).fee)
      ((Back.robot sens).loc (J.cfg,table,Pass.pack [],0) []) := by
  have t := Back.sound sens (amount J) J.speed e.speed (show 0 < k+3 by omega) e.pos e.two
  exact v.b.cover rfl t

end Wire
end NR15.WP
