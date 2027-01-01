import FastLDMI.Blocking.Pipe.StreamCharge

/-! Stage-wide bounds including all DFS nodes, provisional operations, and lower queries. -/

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
omit [Fintype I]

structure Receipt (c : Machine I X) (T : Finset I)
    (m : Y → ℕ) (courier : Courier step)
    (b : Receiver X I K Y) (F G : Finset X) (a : Arrival X I K Y) : Prop where
  ledger : Traced c T G courier a.final
  names : a.final.tape.demand m + F.card ≤
    b.tape.demand m + (c.available b.tape F).card + G.card + 1
  active : a.active ≤ G.card + 1
  cuts : a.retained ≤ 14 * G.card + 6
  schedule : a.scheduled ≤ 6 * G.card + 6 + 4 * c.H.card
  dfs : a.visits ≤ 17 * G.card + 6
  calls : courier.calls a.final.tape.child ≤
    courier.calls b.tape.child + 31 * G.card + 12

theorem bonus_cap : bonus q₀ n₀ ≤ n₀ := by cases q₀ <;> simp [bonus]

theorem room_cap : roomValue b c T ≤ 4 * c.H.card := Nat.mul_le_mul_left _
  (card_le_card inter_subset_right)

theorem held_cap (v : StrictAnti c.ord) :
    held b c T F ≤ 4 * F.card := by
  apply Nat.mul_le_mul_left
  rw [←card_image_of_injective (localNames c T F b.forecast) v.injective]
  apply card_le_card
  intro a m
  obtain ⟨i,h,rfl⟩ := mem_image.mp m
  exact (mem_filter.mp h).2

theorem Charge.receipt (mono : F ⊆ G) (p : Charge c T m courier b F G a) :
    Receipt c T m courier b F G a := by
  have x := p.active
  have a₀ := regions_le (z₀:=b.gate) (F:=F)
  have e := bonus_cap (q₀:=a.reply) (n₀:=1)
  have k : a.active ≤ G.card + 1 := by omega
  have h := held_cap (b:=b) (T:=T) (F:=F) p.ledger.access.order
  have t := p.cuts
  have l := bonus_cap (q₀:=a.reply) (n₀:=4 * G.card)
  have d : a.retained ≤ 14 * G.card + 6 := by
    have m : F.card ≤ G.card := card_le_card mono
    omega
  have z := p.dfs
  have y := bonus_cap (q₀:=a.reply) (n₀:=G.card)
  have f := fuel_cap (c:=c) (s₀:=b.tape) (F:=F)
  have j : a.visits ≤ 17 * G.card + 6 := by omega
  refine ⟨p.ledger,?_,k,d,?_,j,?_⟩
  · have r := p.names
    unfold Machine.credit at r
    omega
  · have r := p.schedule
    have v := room_cap (b:=b) (c:=c) (T:=T)
    omega
  have r := p.calls
  omega

end Memo
end
end FastLDMI.Blocking.Route.Pipe
