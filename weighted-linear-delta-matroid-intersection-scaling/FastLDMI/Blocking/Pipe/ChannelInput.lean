import FastLDMI.Blocking.Pipe.InflowBound

/-! DP2 composes. A transmitted history supplies a coherent, size-bounded packet stream to the next stage. -/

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

theorem Mailroom.inflow (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (g : U ⊆ L \ S) {W : Type} {d : W} :
    Inflow c A S L U n₁ (c.launch (L \ S) A d μ).tape (readMail p c S L ms) := by
  refine ⟨r.coherent,le_trans (card_le_card ?_) (arrivals_le (p:=p) r.size)⟩
  intro e v
  rcases labels_iff.mp v with t|⟨x,h⟩
  · exact mem_union.mpr (.inl <| mem_union.mpr (.inl <| mem_union.mpr (.inl t)))
  exact r.entry g (r.endpoints h).2

theorem Transcript.mailroom (h : SoundSink A S L sink)
    (w : Wiring c (L \ S) μ budget p)
    (g : c.H ⊆ L \ S)
    (t : Transcript (logged sink) Journal.serial ⟨y₀,[]⟩ ms s R win)
    (d : Outbound c.ord A (L \ S) U n₁ (journal sink) Journal.meter s)
    (f : Portable c.ord (L \ S) μ (journal sink) s)
    (a : s.serial ≤ budget) :
    ∃ Z, Mailroom c A S L U μ p budget n₁ Z ms := by
  have e : s.log = ms := t.log
  obtain ⟨Z,v,b,j,u⟩ := d
  have z (e₀ x) (m : tagged ms e₀ x) : (journal sink).seen s e₀ x := by
    change tagged s.log _ _
    rwa [e]
  have c₀ : Numbered ms 0 budget :=
    ⟨fun i l => ⟨Nat.zero_le _,((t.indexed.runs _ l).2.trans_le a)⟩,
      t.indexed.distinct⟩
  unfold Journal.meter at v
  rw [e] at v
  exact ⟨_,w,g,c₀,v,b,fun _ _ k => j _ _ (z _ _ k),
    fun _ _ _ l k => u _ _ _ (z _ _ l) (z _ _ k),
    fun _ _ l => f _ _ (z _ _ l),t.anchor h⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
