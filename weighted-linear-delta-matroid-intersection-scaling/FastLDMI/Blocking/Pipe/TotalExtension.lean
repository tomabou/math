import FastLDMI.Blocking.Pipe.Procedure

/-! Two private serials suffice to give a deterministic reply even for unrelated malformed logs. The replay theorem excludes these log extensions. -/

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

theorem Wiring.test (w : Wiring c (L \ S) μ budget p) (n : 2 ≤ budget)
    (s : Seeded A S L c n₀ μ)
    (x : Signal L letter.x) (y : Signal L letter.y) :
    Admissible c S L F (c.launch (L \ S) A y₀ μ).tape (letter.test p) := by
  have a := w.right 0 (by omega)
  have b := w.right 1 (by omega)
  have v := s.scheme.later
  refine ⟨w.out v a,w.out v b,a.legal,b.legal,a.clean x,(a.clean x).admit (b.clean y) ?_⟩
  intro e
  exact (Nat.one_ne_zero (w.numbers 1 (by omega) 0 (by omega) e)).elim

def extendProcedure (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (okay : Y → Prop) (step : Deck.Child X Y I K) (p : Ports X)
    (init : Receiver X I K Y) : Sink X (Receiver X I K Y) I K :=
  fun b m t q R =>
    let r := Procedure A S L c okay step b (m.pack p c (L \ S))
    r t q R ∨ ((¬∃ u a T, r u a T) ∧ t = b ∧
      ∃ u, Procedure A S L c okay step init (m.test p) u q R)

theorem extension_unique (k : Deck.Unique step) :
    Sink.Unique (extendProcedure A S L c okay step p b) := by
  intro u m v a R w d W h f
  rcases h with l|⟨n,rfl,z,r⟩ <;> rcases f with j|⟨g,rfl,z',r'⟩
  · exact l.unique k j
  · exact (g ⟨_,_,_,l⟩).elim
  · exact (n ⟨_,_,_,j⟩).elim
  exact ⟨rfl,(r.unique k r').2⟩

theorem extension_sound (g : Deck.Good A S L c.H okay step)
    (k : Deck.Unique step) (w : Wiring c (L \ S) μ budget p) (n : 2 ≤ budget)
    (s : Seeded A S L c n₀ μ) (u : okay y₀) :
    SoundSink A S L (extendProcedure A S L c okay step p (c.launch (L \ S) A y₀ μ)) := by
  refine ⟨?_,?_,extension_unique k⟩
  · intro b m h
    by_cases e : ∃ t q R, Procedure A S L c okay step b (m.pack p c (L \ S)) t q R
    · obtain ⟨_,_,_,v⟩ := e
      exact ⟨_,_,_,.inl v⟩
    have r := (s.ready (Y:=Y) (y₀:=y₀) (A:=A) (F:=∅) (by simp)).room
    obtain ⟨t,q,R,z⟩ := procedure_ready (j:=m.test p) (F:=∅) g (s.start u)
      r h (fun x => w.test n s x h)
    exact ⟨_,_,_,.inr ⟨e,rfl,t,z⟩⟩
  intro b m t q R h
  rcases h with v|⟨_,_,_,v⟩ <;> exact v.returns

end Memo
end
end FastLDMI.Blocking.Route.Pipe
