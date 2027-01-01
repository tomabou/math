import FastLDMI.Blocking.Pipe.Scalar.Dossier

/-! Projecting the replay cannot increase the number of recorded scalar transitions. -/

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
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {fn : P → R} {west east : List Q}
variable {events more : List (StageEvent I P Q R)} {endAt final : Option R}
variable {raw msg msgs : List (Mail X I K)} {payload : List (Shipment I X K)}
    {stamp : ℕ → X} {bids : List (Bid D I K)}
theorem strip_weight (w : Zone I X K) (μ : List X) (b : Assembly I (Mail X I K))
    (s : Sheet (segment w μ b).stack) :
    (stripLayer w μ b s).1.1.length + (stripLayer w μ b s).1.2.length +
      Sheet.weight b.stack (stripLayer w μ b s).2 ≤ Sheet.weight (segment w μ b).stack s := by
  change s.1.1.length + s.2.2.2.2.1.1.length +
    Sheet.weight b.stack s.2.2.2.2.2.2.2 ≤
    s.1.1.length + (s.2.1.1.length + (s.2.2.1.1.length + (s.2.2.2.1.1.length +
    (s.2.2.2.2.1.1.length + (s.2.2.2.2.2.1.1.length +
    (s.2.2.2.2.2.2.1.1.length + Sheet.weight b.stack s.2.2.2.2.2.2.2))))))
  omega

theorem line_weight (w : Zone I X K) (μ : List X) (L : Finset I) (hs : List (Finset I))
    (s : Sheet (line w μ L hs).stack) :
    (stripLine w μ L hs s).weight ≤ Sheet.weight (line w μ L hs).stack s := by
  induction hs generalizing L with
  | nil => exact le_rfl
  | cons H hs ih =>
    let b := line w μ (L \ H) hs
    let z := (w.atLive L).slab H
    let a := stripLayer z μ b s
    refine le_trans ?_ (strip_weight z μ b s)
    have g := ih (L \ H) a.2
    change ((stripLine w μ (L \ H) hs a.2).add a.1).weight ≤
      a.1.1.length + a.1.2.length + Sheet.weight b.stack a.2
    change _ ≤ Sheet.weight b.stack a.2 at g
    simp only [Dossier.add,Dossier.weight,List.map_cons,List.sum_cons] at g ⊢
    omega

theorem script_weight (w : Zone I X K) (μ : List X) (hs : List (Finset I))
    {s : Sheet (conveyor w μ hs D).stack}
    (h : Causal (conveyor w μ hs D).stack (conveyor w μ hs D).init bids win bill s) :
    (stripScript w μ hs D s).1.length + (stripScript w μ hs D s).2.weight ≤ bill.ticks := by
  rw [← h.count]
  exact (Nat.add_le_add_left (line_weight w μ w.live hs s.2.2) s.2.1.1.length).trans
    (Nat.le_add_left _ s.1.1.length)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
