import FastLDMI.Blocking.Pipe.Scalar.Transfer

/-! Assembly of the actual finite stack with raw left references, the release relay and an explicit right operand credit. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap : ℕ} {link : Memo.Link X I K}

def Zone.slab (w : Zone I X K) (H : Finset I) : Zone I X K :=
  {w with plan := w.plan.slab H}

def Zone.atLive (w : Zone I X K) (L : Finset I) : Zone I X K :=
  {w with live := L}

def prepared (w : Zone I X K) (μ : List X) : Physical I X K :=
  ((∅,rearStart w.plan w.matrix w.T μ),(frozen w.plan,[]))

def segment (w : Zone I X K) (μ : List X) (lower : Assembly I (Mail X I K)) :=
  mount (unpack w.ports w.plan w.sources w.live) none
    (mount (front w) (frontStart w.plan)
      (deliver (preA w.plan w.T) (preB w.plan w.T)
        (mount (desk w) (prepared w μ)
          (mount (atLeft w) none (mount (handOver w) none lower)))))

def line (w : Zone I X K) (μ : List X) :
    Finset I → List (Finset I) → Assembly I (Mail X I K)
  | _,[] => Conveyor.sourceTest w.plan.row w.sources
  | L,H::hs => segment ((w.atLive L).slab H) μ (line w μ (L \ H) hs)

def conveyor (w : Zone I X K) (μ : List X) (hs : List (Finset I)) (D : Type) :=
  mount (terminalStream I K D) none
    (mount (openPair w.plan.row w.live w.stamp) (0,none) (line w μ w.live hs))

theorem segment_ok (w : Zone I X K) (fit : Fits id h₀ h₁)
    (g : Scheme w.T w.H w.plan.base w.matrix) (o : StrictAnti w.plan.ord) :
    Fits id (carrier w.flag w.matrix w.sources w.live w.plan μ w.ports h₀)
      (segment w μ h₁) := by
  have h₂ := fit.mountSim (right_sim w) (rfl : (none : Option (Mail X I K)) = none)
  have h₃ := h₂.mountSim (left_sim w) (show shifted w none none from rfl)
  have e : enough w (∅,rearStart w.plan w.matrix w.T μ) (prepared w μ) :=
    ⟨rfl,∅,.initial g o⟩
  have h₄ := h₃.mountSim (desk_sim w) e
  have h₅ := h₄.common (prefetch (preB w.plan w.T)) none
  have h₆ := h₅.common (prefetch (preA w.plan w.T)) none
  have h₇ := h₆.common (front w) (frontStart w.plan)
  exact h₇.common _ none

theorem line_ok (w : Zone I X K) (h : Cascade w.matrix w.sources w.plan μ w.ports cap L hs link) :
    Fits id (convoy w.flag w.matrix w.sources w.plan μ w.ports L hs) (line w μ L hs) := by
  induction h with
  | bottom => exact .same _
  | @push L H hs d s u x ih => exact segment_ok ((w.atLive L).slab H) ih s.scheme s.order

theorem conveyor_ok (w : Zone I X K)
    (h : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs link) :
    Fits id (traffic (D₀:=D) w.flag w.matrix w.sources w.plan μ w.ports w.live hs w.stamp)
      (conveyor w μ hs D) :=
  ((line_ok w h).common _ (0,none)).common _ none

theorem line_depth (w : Zone I X K) (μ : List X) (L : Finset I) (hs : List (Finset I)) :
    (line w μ L hs).clock = 7*hs.length+1 := by
  induction hs generalizing L with
  | nil => rfl
  | cons H hs ih =>
    change (line w μ (L \ H) hs).clock + 7 = _
    rw [ih,List.length_cons];omega

theorem conveyor_depth (w : Zone I X K) (μ : List X) (hs : List (Finset I)) (D : Type) :
    (conveyor w μ hs D).clock = 7*hs.length+3 := by
  change (line w μ w.live hs).clock + 2 = _
  rw [line_depth]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
