import FastLDMI.Blocking.Pipe.Room

/-! Deterministic completion on every coherent list and a single credit account for the entire consumed prefix. -/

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

theorem stream (g : Deck.Good A S L c.H okay step)
    (u : Receptive A S L c okay b)
    (d : Coherent c S L F b.tape qs)
    (n : Space c (L \ S) n₀ b F) (z : (labels F qs).card ≤ n₀) :
    ∃ rs ys a, Stream A S L c step b rs ys a ∧
      rs <+: qs ∧ (wins a.reply = false → rs = qs) := by
  induction qs generalizing b F with
  | nil => exact ⟨_,_,_,.nil,List.prefix_rfl,fun _ => rfl⟩
  | cons j qs ih =>
    obtain ⟨a,t⟩ := receive g u d.first n.room
    cases e : a.reply with
    | win plan => exact ⟨_,_,_,.win t e,⟨qs,rfl⟩,fun f => by rw [e] at f;contradiction⟩
    | loss W =>
      have p := t.valid g u d.first n.room
      obtain ⟨w,h⟩ := t.shield g u d.first n.room
      have n' := n.transfer u t p e ((card_le_card labels_one).trans z)
      obtain ⟨rs,ys,c,r,⟨v,f⟩,y⟩ := ih p.state (d.next w h) n' z
      exact ⟨_,_,_,.more t e r,⟨v,by rw [List.cons_append,f]⟩,
        fun l => by rw [y l]⟩

theorem Stream.charge (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m)
    (u : Receptive A S L c okay b) (t : Traced c (L \ S) F courier b)
    (d : Coherent c S L F b.tape qs)
    (n : Space c (L \ S) n₀ b F) (z : (labels F qs).card ≤ n₀)
    (p : Stream A S L c step b qs ys a)
    (r : Required c F a.paid) :
    Charge c (L \ S) m courier b F (labels F qs) a := by
  induction p generalizing F with
  | nil => exact .idle t
  | win v _ => exact v.charge g meter u t d.first n.room r
  | more v e q ih =>
    have y := v.charge g meter u t d.first n.room (r.sub subset_union_left)
    have a := v.valid g u d.first n.room
    obtain ⟨f,h⟩ := v.shield g u d.first n.room
    have n' := n.transfer u v a e ((card_le_card labels_one).trans z)
    have l := ih a.state y.ledger (d.next f h) n' z
      ((r.sub subset_union_right).enlarge Packet.enlarges)
    exact y.chain e l

end Memo
end
end FastLDMI.Blocking.Route.Pipe
