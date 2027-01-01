import FastLDMI.Blocking.Pipe.Tier.NovelIncrease

/-! A single potential for component contraction, new pairs, available native names and remaining local splits. -/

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

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
def mass (c : Machine I X) (T : Finset I) (F : Finset X) (φ : I → I) :=
  (localNames c T F φ).card

def stock (c : Machine I X) (T : Finset I) (O F : Finset X)
    (b : Receiver X I K (Journal X Y I K)) :=
  10 * credit c O F b.tape + 40 * (c.available b.tape O).card +
  40 * mass c T F b.forecast

def total (r : Reader I X) (s : Tape X I K (Journal X Y I K)) :=
  10 * s.demand Journal.meter + 10 * expense r s

def Balance (r : Reader I X) (c : Machine I X) (T : Finset I)
    (O F G : Finset X)
    (b : Receiver X I K (Journal X Y I K))
    (a : Arrival X I K (Journal X Y I K)) (pairs work : ℕ) :=
  total r a.final.tape + work + carry a.reply (stock c T O G a.final) + 10 * F.card ≤
    total r b.tape + stock c T O F b + 10 * G.card + 10 * pairs + bonus a.reply 100

theorem mass_step
    (u : Receptive A S L c ok b)
    (t : Traced c (L \ S) F (journal sink) b)
    (v : Admissible c S L F b.tape j)
    (q : Supplied A S L c b.forecast (j.start b.tape) (j.supply t₀))
    (p : Compare A S L c (logged sink) b.forecast b.truth (j.start b.tape) (j.supply t₀) p₀)
    (f : SuppliedNames c b.forecast (j.start b.tape) (j.supply t₀) (j.names F) p₀.paid)
    (e : p₀.reply = .loss W) :
    t₀.splits - 1 + mass c (L \ S) (j.names F)
      (b.advance (L \ S) j t₀ p₀).final.forecast ≤
        mass c (L \ S) F b.forecast := by
  have a := t.exposed.mono (Packet.enlarges (j:=j))
  have z : Exposed c (L \ S) (j.names F) (over (L \ S) b.forecast t₀.visited) :=
    (p.local_charge u.context q a f.toRich e).1
  have l : t₀.splits - 1 +
      (anchors c.H (over (L \ S) b.forecast t₀.visited) (L \ S)).card ≤
      (anchors c.H b.forecast (L \ S)).card := q.route.charge u.context.scheme
  rw [←z.count,←a.count,v.local u] at l
  rw [mass,mass,(Receiver.forecast_of e).1]
  omega

theorem other_work {d₀ d₁ x₀ x₁ w a₀ a₁ h₀ h₁ s p : ℕ}
    (d : d₁ + a₁ ≤ d₀ + a₀ + 2)
    (x : x₁ + d₀ ≤ x₀ + d₁)
    (j : a₁ ≤ a₀)
    (h : s - 1 + h₁ ≤ h₀)
    (k : w ≤ 4*s + 2)
    (t : a₀ ≤ a₁ → s ≤ 1 → 10*x₁ + w ≤ 10*x₀ + 10*p) :
    10*x₁ + w + 40*a₁ + 40*h₁ ≤ 10*x₀ + 10*p + 40*a₀ + 40*h₀ := by
  by_cases l : a₀ ≤ a₁
  · by_cases m : s ≤ 1
    · have g := t l m; omega
    omega
  omega

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

