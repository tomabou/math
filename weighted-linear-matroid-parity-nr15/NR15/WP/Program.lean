import NR15.WP.Pin
import NR15.Run.Robot
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

abbrev UnitCode (F X Y : Type) [Field F] [DecidableEq F] := Robot F X (Msg F) Y

structure Rate (X : Type) where
  ok : X → Prop
  cap : ℕ
  batch : ℕ
  fee : ℝ

variable {prog : UnitCode F X Y} {rate : Rate X} {u₁ u₂ u₃ : X}
  {lst next last : List Y} {cmd : Y} {x₀ x₃ : Msg F} {z₁ z₂ : Z × Hub F}
  {ins : List (Msg F)}

def runLayer (prog : UnitCode F X Y) (rate : Rate X) (chan : Channel F Z) :=
  chan.layer (prog.action rate.ok rate.cap rate.batch rate.fee) real

def states (prog : UnitCode F X Y) (a : X) (l : List Y) (t : Z × Hub F) :=
  (prog.loc a l,t)

def Runs (prog : UnitCode F X Y) (rate : Rate X) (chan : Channel F Z)
    (a : X) (l : List Y) (t : Z × Hub F) (b : X) (m : List Y) (w : Z × Hub F) (c : ℕ) :=
  runLayer prog rate chan (states prog a l t) [] (states prog b m w) c

theorem Runs.chain (v : Runs prog rate chan u₁ lst z₁ u₂ next z₂ i)
    {z₃ : Z × Hub F}
    (w : Runs prog rate chan u₂ next z₂ u₃ last z₃ j)
    (g : chan.Laws) : Runs prog rate chan u₁ lst z₁ u₃ last z₃ (i+j) :=
  g.layer.left v w

theorem Runs.emit (v : prog.tick (prog.loc u₁ lst,cmd) = ((prog.loc u₂ next,i),x₀))
    (w : real x₀ = true) (e : chan z₁ [x₀] z₂ j) :
    Runs prog rate chan u₁ (cmd::lst) z₁ u₂ next z₂ (i+1+j) :=
  Port.emit (Robot.pulse v) w e

theorem Runs.internal (v : prog.tick (prog.loc u₁ lst,cmd) = ((prog.loc u₂ next,i),blank F))
    (g : chan.Laws) :
    Runs prog rate chan u₁ (cmd::lst) z₁ u₂ next z₁ (i+1) :=
  g.silent (Robot.pulse v) rfl

theorem Runs.receive (v : prog.enter (u₁,x₀) = ((prog.loc u₂ next,i),blank F))
    (h : Runs prog rate chan u₂ next z₁ u₃ last z₂ j)
    (g : chan.Laws) :
    runLayer prog rate chan (states prog u₁ [] z₁) [x₀] (states prog u₃ last z₂) (i+j) :=
  g.layer.right (g.head (Robot.take v) rfl) h

def Stage (prog : UnitCode F X Y) (rate : Rate X) (chan : Channel F Z) :=
  stage chan (prog.action rate.ok rate.cap rate.batch rate.fee)

theorem idle_relay (h : Relay chan conf z)
    (u : ∀ m, relay m = true → prog.enter (u₁,m) = ((prog.loc u₁ [],0),m)) :
    Relay (Stage prog rate chan) conf (prog.loc u₁ [],z) :=
  h.front fun _ v => Robot.take (u _ v)

end NR15.WP
