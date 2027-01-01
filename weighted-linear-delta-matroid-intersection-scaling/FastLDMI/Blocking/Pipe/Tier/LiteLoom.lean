import FastLDMI.Blocking.Pipe.Tier.LiteSignal

/-! The marked stack has the same seven local stages, the original terminal stream, and the same physical simulation through the guarded desk. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {μ : List X} {p : Ports X} {hs : List (Finset I)} {q : Memo.Link X I K}
    {D : Type} {asks : List (Bid D I K)} {out : Ending D q}
    {R : Finset I} {hit : Bool} {cap width quota : ℕ} {σ : ℕ → X}
    {x₀ y₀ : Spool.Bill I} {r : q.Queue} {z : ℕ}

def loaded (mode : Bool) (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) : Finset I → List (Finset I) → Assembly I (Mail X I K)
  | _,[] => sink c.row S
  | L,H::hs => carrier mode A S L (c.slab H) μ p (loaded mode A S c μ p (L \ H) hs)

def lead (mode : Bool) (A : I → I → K) (S : Finset I) (c : Machine I X)
    (μ : List X) (p : Ports X) (L : Finset I) (hs : List (Finset I))
    (σ : ℕ → X) : Assembly I (Bid D I K) :=
  mount (terminalStream I K D) none
    (mount (openPair c.row L σ) (0,none) (loaded mode A S c μ p L hs))

def loom (w : Zone I X K) (μ : List X) :
    Finset I → List (Finset I) → Assembly I (Mail X I K)
  | _,[] => sink w.plan.row w.sources
  | L,H::hs => segment ((w.atLive L).slab H) μ (loom w μ (L \ H) hs)

def stack (w : Zone I X K) (μ : List X) (hs : List (Finset I)) (D : Type) :=
  mount (terminalStream I K D) none
    (mount (openPair w.plan.row w.live w.stamp) (0,none) (loom w μ w.live hs))

theorem loom_ok (w : Zone I X K)
    (h : Cascade w.matrix w.sources w.plan μ w.ports cap L hs q) :
    Scalar.Fits id (loaded w.flag w.matrix w.sources w.plan μ w.ports L hs)
      (loom w μ L hs) := by
  induction h with
  | bottom => exact .same _
  | @push L H hs d s u x ih => exact segment_ok ((w.atLive L).slab H) ih s.scheme s.order

theorem stack_ok (w : Zone I X K)
    (h : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs q) :
    Scalar.Fits id (lead (D:=D) w.flag w.matrix w.sources w.plan μ w.ports w.live hs w.stamp)
      (stack w μ hs D) :=
  ((loom_ok w h).common _ (0,none)).common _ none

theorem loom_depth (w : Zone I X K) (μ : List X) (L : Finset I) (hs : List (Finset I)) :
    (loom w μ L hs).clock = 7*hs.length+1 := by
  induction hs generalizing L with
  | nil => rfl
  | cons H hs ih =>
    change (loom w μ (L \ H) hs).clock + 7 = _
    rw [ih,List.length_cons];omega

theorem stack_depth (w : Zone I X K) (μ : List X) (hs : List (Finset I)) (D : Type) :
    (stack w μ hs D).clock = 7*hs.length+3 := by
  change (loom w μ w.live hs).clock + 2 = _
  rw [loom_depth]

def terminalBound (cap : ℕ) := serialBudget cap

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

