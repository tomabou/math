import FastLDMI.Blocking.Pipe.Inlet

/-! Renamed packets agree with the new base table and avoid the receiver's spare list. -/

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

theorem TerminalSlot.clean (v : TerminalSlot c (L \ S) μ e) (h : Signal L x) :
    Consistent L (c.launch (L \ S) A y₀ μ).tape e x :=
  ⟨h,fun m => (v.1 m).elim,v.2⟩

theorem TerminalSlot.legal (v : TerminalSlot c T μ e) : Licensed c T F e :=
  .inr (fun i m w => v.1 (mem_image.mpr ⟨i,m,w⟩))

theorem Mailroom.coherent (r : Mailroom c A S L U μ p budget n₁ Z ms) :
    Coherent c S L (U.image c.ord) (c.launch (L \ S) A y₀ μ).tape
      (readMail p c S L ms) := by
  refine ⟨fun _ _ h => r.outside (r.endpoints h).2,?_,?_,?_⟩
  · intro e x h
    rcases r.admit (r.endpoints h).2 with t|⟨i,m,g,rfl,w⟩
    · exact t.legal
    exact .inl (mem_image_of_mem _ (mem_sdiff.mp m).1)
  · intro e x h
    obtain ⟨l,f⟩ := r.endpoints h
    rcases r.admit f with t|⟨i,m,g,rfl,rfl⟩
    · exact t.clean l
    refine ⟨l,?_,fun t => r.wire.ring _ t (mem_image_of_mem _ g)⟩
    intro _
    simp only [Machine.launch,Machine.baseTable,rowTable_get r.wire.order.injective]
  intro _ _ _ u v
  exact r.stable (r.endpoints u).2 (r.endpoints v).2

def serials (p : Ports X) (ms : List (Mail X I K)) :=
  ((ms.filter Mail.anonymous).map (fun j => p.serial j.number)).toFinset

theorem serials_le : (serials p ms).card ≤ ms.countP Mail.anonymous := by
  exact (List.toFinset_card_le _).trans (by simp [List.countP_eq_length_filter])

end Memo
end
end FastLDMI.Blocking.Route.Pipe
