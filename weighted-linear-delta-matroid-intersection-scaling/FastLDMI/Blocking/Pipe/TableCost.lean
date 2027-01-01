import FastLDMI.Blocking.Pipe.ProgramInput

/-! The effective charges of one arrival, separated from its whole provisional expansion. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

def carry (p : Reply I K) (k : ℕ) :=
  match p with
  | .loss _ => k
  | .win _ => 0

def held (b : Receiver X I K Y) (c : Machine I X) (T : Finset I) (F : Finset X) :=
  4 * (localNames c T F b.forecast).card

def roomValue (b : Receiver X I K Y) (c : Machine I X) (T : Finset I) :=
  4 * (anchors c.H b.forecast T).card

structure Charge (c : Machine I X) (T : Finset I)
    (m : Y → ℕ) (courier : Courier step)
    (b : Receiver X I K Y) (F G : Finset X) (a : Arrival X I K Y) : Prop where
  ledger : Traced c T G courier a.final
  names : a.final.tape.demand m + c.reserve a.final.tape G a.reply + F.card ≤
    c.credit m b.tape F + G.card + bonus a.reply 1
  dfs : a.visits + c.after a.final.tape G a.reply + 2 * F.card ≤
    c.fuel b.tape F + 2 * G.card + a.retained + bonus a.reply G.card
  calls : courier.calls a.final.tape.child ≤
    courier.calls b.tape.child + (a.visits + a.retained)
  active : a.active + carry a.reply (regions a.final.gate G) + F.card ≤
    regions b.gate F + G.card + bonus a.reply 1
  cuts : a.retained + carry a.reply (held a.final c T G) ≤
    6 * a.active + held b c T F + bonus a.reply (4 * G.card)
  schedule : a.scheduled + carry a.reply (roomValue a.final c T) ≤
    6 * a.active + roomValue b c T

theorem skip_charge (u : Receptive A S L c okay b)
    (t : Traced c (L \ S) F courier b)
    (v : Admissible c S L F b.tape j) :
    Charge c (L \ S) m courier b F (j.names F) (b.skip j) := by
  have p := v.deposit (m:=m) u.ready t.active
  refine ⟨v.open u t,p.credit,?_,?_,?_,?_,le_rfl⟩
  · change 0 + c.fuel (j.start b.tape) (j.names F) + 2 * F.card ≤ _
    rw [zero_add]
    exact p.fuel
  · change courier.calls (j.start b.tape).child ≤ _
    rw [Packet.static.1]
    exact le_rfl
  · change 0 + regions b.gate (j.names F) + F.card ≤ _
    rw [zero_add]
    exact regions_expand
  change 0 + 4 * (localNames c (L \ S) (j.names F) b.forecast).card ≤
    6 * 0 + 4 * (localNames c (L \ S) F b.forecast).card + 0
  rw [v.local u]
  exact le_rfl

end Memo
end
end FastLDMI.Blocking.Route.Pipe
