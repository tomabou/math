import FastLDMI.Blocking.Pipe.ReplayBasis

/-! Replay of any coherent nested transcript never uses the auxiliary totalization. -/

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

def Replayable (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (step : Deck.Child X Y I K) (p : Ports X)
    (b : Receiver X I K Y) (ms : List (Mail X I K)) (b' : Receiver X I K Y)
    (R : Finset I) (w : Bool) :=
  ∀ ⦃F n⦄, Receptive A S L c okay b →
    Coherent c S L F b.tape (readMail p c S L ms) →
    Space c (L \ S) n b F → (labels F (readMail p c S L ms)).card ≤ n →
    Replayed A S L c step b (readMail p c S L ms) b' R w

theorem replay_loss (g : Deck.Good A S L c.H okay step)
    (d : Services A S L c okay step p service)
    (m : service b letter b₁ (.loss W) R)
    (r : Replayable A S L c okay step p b₁ ms b₂ U win) :
    Replayable A S L c okay step p b (letter :: ms) b₂ (R ∪ U) win := by
  intro F n u v f z
  rw [readMail_cons] at v z ⊢
  by_cases h : spot c.row L letter.x = none
  · obtain ⟨rfl,_,rfl⟩ := d.quiet m h
    rw [if_pos h] at v z ⊢
    exact (r u v f z).pad subset_union_right
  rw [if_neg h] at v z ⊢
  obtain ⟨a,t,l,e,rfl⟩ := d.delivery g u m h v.first f.room
  rw [←l] at r
  have y := t.valid g u v.first f.room
  obtain ⟨k,q⟩ := t.shield g u v.first f.room
  have f' := f.transfer u t y e ((card_le_card labels_one).trans z)
  exact .pass t e (r y.state (v.next k q) f' z)

theorem Transcript.replay (g : Deck.Good A S L c.H okay step)
    (d : Services A S L c okay step p service)
    (t : Transcript (logged service) Journal.serial src ms dst R win) :
    Replayable A S L c okay step p src.state ms dst.state R win := by
  induction t with
  | stop =>
    intro _ _ _ _ _ _
    exact ⟨_,_,.nil,rfl,Subset.rfl,rfl⟩
  | won v =>
    intro _ _ u f n _
    exact replay_win g d u v.2 f n
  | pass v _ ih => exact replay_loss g d v.2 ih
  | pad _ e ih =>
    intro _ _ u f n l
    exact (ih u f n l).pad e

end Memo
end
end FastLDMI.Blocking.Route.Pipe
