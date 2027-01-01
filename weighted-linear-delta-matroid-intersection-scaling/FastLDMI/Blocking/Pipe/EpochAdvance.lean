import FastLDMI.Blocking.Pipe.EpochFrame

/-! Accounting for either a success or a full rejected chunk without success. -/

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

variable {f₀ f₁ f₂ f₃ : Frame I K}

theorem Frame.Change.solved (g : f₁.valid)
    (v : VerifiedPeriod f₁.A f₁.S f₁.L f₁.color out)
    (m : Change f₁ out f₂ P n₀) :
    f₂.valid ∧ n₀ ≤ P.card ∧
      (invoices f₁.rows f₁.color out.paid).card + f₂.reserve ≤
        f₁.reserve + out.failed.length := by
  cases m with
  | @crop R e l =>
    have a := g.1
    refine ⟨⟨l.shrink a,v.final.prefix a l⟩,le_rfl,?_⟩
    have z : out.spent ∩ f₁.rows ⊆ f₁.rows \ (R \ f₁.S) := by simp [Ending.spent,e]
    have k := v.rate z
    have r : (R \ f₁.S) \ (f₁.L \ f₁.S) = ∅ :=
      sdiff_eq_empty_iff_subset.mpr (sdiff_subset_sdiff l.sub Subset.rfl)
    rw [r,card_empty,mul_zero,add_zero] at k
    exact k
  | update t d a s =>
    obtain ⟨x,y⟩ := t.paid g.1 v d a
    unfold Frame.rows at s
    rw [sdiff_eq_empty_iff_subset.mpr s,card_empty,mul_zero,add_zero] at y
    exact ⟨⟨a.new,x⟩,(t.result g.1 v).1,y⟩

theorem Frame.Change.price (g : f₀.valid) (r : Prepared f₀ f₁)
    (v : VerifiedPeriod f₁.A f₁.S f₁.L f₁.color out)
    (m : Change f₁ out f₂ P n₀) :
    (invoices f₁.rows f₁.color out.paid).card + f₂.reserve ≤
      f₀.reserve + 2 * f₀.added f₁ + out.size := by
  have e : out.failed.length ≤ out.size := Nat.le_add_right ..
  exact (m.solved (r.valid g) v).2.2.trans (Nat.add_le_add r.reserve e)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
