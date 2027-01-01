import FastLDMI.Blocking.Pipe.Scalar.RequestFresh

/-! A bid search stores precisely the address set produced by its most recent run, including trial runs on losing prefixes. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X]
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}


open MM (Result)

open Control
namespace Numeric
variable {D : Type} {W : ℕ} {w : Zone I X K}
    {p : Driver I P Q R} {a b cap limit batch width depth : ℕ}

theorem tour_fresh (l cap fuel : ℕ) {τ : Tower I P R}
    (script : Script X K D W τ) (s : R) (xs : List P) (C : Finset I) :
    let z := (tour l cap fuel script s xs C).value
    Ledger.Fresh C z.ledger z.cache := by
  induction fuel generalizing P R C with
  | zero =>
    cases script with
    | finish => exact .done
    | layer => exact .done
  | succ n ih =>
    cases script with
    | finish => exact .done
    | @layer _ _ _ _ _ _ _ g label k child =>
      let a := pump k label l cap C s.1 xs
      let b := tour l cap n child s.2 a.value.sent a.value.cache
      have m := ih child s.2 a.value.sent a.value.cache
      obtain ⟨v,h,e⟩ := pump_stored k label l cap C s.1 xs
      have p := advance h
      change Ledger.Fresh a.value.cache b.value.ledger b.value.cache at m
      have q : C ∪ a.value.request.columns.toFinset = a.value.cache := p.2.trans e.symm
      have m' := m
      rw [←q] at m'
      rw [tour]
      dsimp only
      split
      · exact .send h.simple p.1 m' .done
      exact .send h.simple p.1 m' (ih (.layer g label k child)
        (a.value.state,b.value.state) a.value.rest b.value.cache)

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
