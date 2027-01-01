import FastLDMI.Blocking.Pipe.Journal

/-! A total service on all nonzero right anchors induces a valid nested comparison primitive. -/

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

structure SoundSink (A : I → I → K) (S L : Finset I) (sink : Sink X Y I K) : Prop where
  total : ∀ s j, Signal L j.y → ∃ v r R, sink s j v r R
  returns : ∀ s j v r R, sink s j v r R →
    Signal L j.y ∧ Correct A S L j.x j.y R r ∧ R ⊆ L
  unique : Sink.Unique sink

theorem SoundSink.logged (p : SoundSink A S (L \ H) sink) :
    Deck.Good A S L H (fun _ => True) (logged sink) := by
  constructor
  · intro u _ t a x y _ n h
    obtain ⟨i,v,q⟩ := h
    let j : Mail X I K := ⟨u.serial,t,a,x,y⟩
    obtain ⟨w,r,R,d⟩ := p.total u.state j ⟨_,mem_sdiff.mpr ⟨v,fun h => q (n _ h)⟩,q⟩
    exact ⟨⟨w,u.log ++ [j]⟩,_,_,rfl,d⟩
  intro u _ t a x y v r R _ _ _ h
  exact ⟨trivial,(p.returns _ _ _ _ _ h.2).2⟩

theorem Transcript.log (p : Transcript (logged sink) Journal.serial s ms t R win) :
    t.log = s.log ++ ms := by
  induction p with
  | stop => rw [List.append_nil]
  | won v => exact v.1
  | pass w p ih => simp only [ih,w.1,List.append_assoc,List.singleton_append]
  | pad _ _ ih => exact ih

theorem Transcript.anchor (h : SoundSink A S L sink)
    (p : Transcript (logged sink) Journal.serial s ms t R win) :
    ∀ j ∈ ms, Signal L j.y := by
  induction p with
  | stop => simp
  | won v =>
    intro j m
    obtain rfl := List.mem_singleton.mp m
    exact (h.returns _ _ _ _ _ v.2).1
  | pass v _ ih =>
    intro j m
    rcases List.mem_cons.mp m with rfl|l
    · exact (h.returns _ _ _ _ _ v.2).1
    exact ih _ l
  | pad _ _ ih => exact ih

end Memo
end
end FastLDMI.Blocking.Route.Pipe
