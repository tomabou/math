import FastLDMI.Blocking.Pipe.Mailroom

/-! Consistency of reused aliases follows from the sender's log. Serial labels are fresh by construction. -/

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
omit [Fintype I]

theorem Mailroom.stable (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (l : Inlet c (L \ S) p ms e x) (d : Inlet c (L \ S) p ms e y) : x = y := by
  generalize h : e = w at d
  cases l with
  | @named a x m =>
    have z := r.sent _ _ m
    cases d with
    | @named b y t =>
      obtain rfl := r.wire.injective z (r.sent _ _ t) h
      exact r.val _ _ _ m t
    | bare n _ => exact (r.wire.disjoint z (r.serial.runs _ n).2 h).elim
  | @bare i m _ =>
    have z := (r.serial.runs _ m).2
    cases d with
    | named t => exact (r.wire.disjoint (r.sent _ _ t) z h.symm).elim
    | @bare j n _ =>
      have f := r.wire.numbers _ z _ (r.serial.runs _ n).2 h
      obtain rfl := r.serial.distinct _ m _ n f
      rfl

theorem Mailroom.admit (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (v : Inlet c (L \ S) p ms e x) :
    TerminalSlot c (L \ S) μ e ∨ ∃ i ∈ U \ c.H, i ∈ L \ S ∧ c.ord i = e ∧ A i = x := by
  cases v with
  | bare m _ => exact .inl (r.wire.right _ (r.serial.runs _ m).2)
  | @named a x m =>
    unfold Ports.rename
    split
    · next k =>
      have b := (r.memo _ _ m).resolve_left
        (fun h => disjoint_left.mp r.extra h (public_sub k))
      obtain ⟨i,h,z,rfl⟩ := b
      obtain ⟨j,n,t⟩ := mem_image.mp k
      obtain rfl := r.wire.order.injective (t.trans z.symm)
      exact .inr ⟨_,mem_sdiff.mpr ⟨h,(mem_sdiff.mp n).2⟩,(mem_sdiff.mp n).1,z,rfl⟩
    exact .inl (r.wire.left _ (r.sent _ _ m))

theorem Mailroom.outside (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (v : Inlet c (L \ S) p ms e x) : Outside c e := by
  cases v with
  | named m => exact r.wire.shared r.slab (r.sent _ _ m)
  | bare m _ => exact r.wire.out r.slab (r.wire.right _ (r.serial.runs _ m).2)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
