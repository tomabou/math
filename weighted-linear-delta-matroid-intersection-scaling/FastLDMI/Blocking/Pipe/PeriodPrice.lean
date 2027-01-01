import FastLDMI.Blocking.Pipe.Award

/-! Period charge paid by rejected terminal pairs, retired ordinary indices, and color mergers. Opening a new ordinary row adds at most two credits. -/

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

variable {service : Sink X (Receiver X I K Y) I K}
    {a₀ a₁ a₂ : Arrival X I K Y}
    {src dst : Journal X (Receiver X I K Y) I K}

variable {d u : Link X I K} {cap width depth : ℕ}
    {endq : d.Queue} {hs : List (Finset I)}

variable {D₀ : Type} {stamp : ℕ → X} {v₀ v₁ v₂ : d.Queue}

variable {bid : Bid D₀ I K} {bids failed pending : List (Bid D₀ I K)}

variable {out out' : Ending D₀ d} {hit : Hit D₀ I K}

def balance (U : Finset I) (φ : I → I) := U.card + (U.image φ).card

theorem balance_le : balance U φ ≤ 2 * U.card := by
  have l : (U.image φ).card ≤ U.card := card_image_le
  unfold balance
  omega

theorem sdiff_balance :
    (T \ U).card + U.card = T.card + (U \ T).card := by
  have s := card_sdiff_add_card_inter T U
  have r := card_sdiff_add_card_inter U T
  rw [inter_comm U T] at r
  omega

theorem VerifiedPeriod.rate (v : VerifiedPeriod A S L φ out)
    (r : out.spent ∩ (L \ S) ⊆ (L \ S) \ U) :
    (invoices (L \ S) φ out.paid).card + balance U (renew (L \ S) U out.colors) ≤
      balance (L \ S) φ + out.failed.length + 2 * (U \ (L \ S)).card := by
  have c := v.cost
  have z := renewal (T:=L \ S) (U:=U) (φ:=out.colors)
  have o := sdiff_balance (T:=L \ S) (U:=U)
  have k := card_le_card r
  unfold balance
  omega

theorem VerifiedPeriod.exhausted (v : VerifiedPeriod A S L φ out)
    (p : out.winner = none) :
    (invoices (L \ S) φ out.paid).card ≤ balance (L \ S) φ + out.failed.length := by
  have h := v.cost
  simp [Ending.spent,p] at h
  unfold balance
  omega

theorem Award.paid (h : Guide A S L)
    (v : VerifiedPeriod A S L φ out) (p : Award A S L out hit P n₀)
    (z : Dual A S P hit.request.x hit.request.y D) (t : Evolve A B D S L P T R) :
    Palette B T R (renew (L \ S) (R \ T) out.colors) ∧
      (invoices (L \ S) φ out.paid).card +
          balance (R \ T) (renew (L \ S) (R \ T) out.colors) ≤
        balance (L \ S) φ + out.failed.length + 2 * ((R \ T) \ (L \ S)).card :=
  ⟨v.final.remains h.upper (p.result h v).2.best z t,v.rate (p.gone h v z t)⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
