import FastLDMI.Blocking.Pipe.Transcript

/-! Attach a bounded-history proof witness to a service. A message is assigned a fresh serial on admission. -/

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
omit [Fintype I]

structure Journal (X Y I K : Type) where
  state : Y
  log : List (Mail X I K)

abbrev Sink (X Y I K : Type) :=
  Y → Mail X I K → Y → Reply I K → Finset I → Prop

variable {sink : Sink X Y I K} {s t : Journal X Y I K}

def Journal.serial (s : Journal X Y I K) := s.log.length

def Journal.meter (s : Journal X Y I K) := s.log.countP Mail.anonymous

def Journal.seen (s : Journal X Y I K) (e : X) (x : I → K) :=
  ∃ j ∈ s.log, j.mark e x

def logged (sink : Sink X Y I K) : Deck.Child X (Journal X Y I K) I K :=
  fun s t a x y u q R =>
    let m : Mail X I K := ⟨s.serial,t,a,x,y⟩
    u.log = s.log ++ [m] ∧ sink s.state m u.state q R

def journal (sink : Sink X Y I K) : Courier (logged sink) where
  seen := Journal.seen
  calls := Journal.serial
  add := by
    intro s t a x y u q R m b z h
    obtain ⟨j,v,g⟩ := h
    rw [m.1,List.mem_append,List.mem_singleton] at v
    rcases v with l|rfl
    · exact .inl ⟨_,l,g⟩
    exact .inr g
  inc := by
    intro s t a x y u q R m
    simp only [Journal.serial,m.1,List.length_append,List.length_singleton,le_refl]

theorem journal_meter {valid : Journal X Y I K → Prop} :
    Deck.Meters (logged sink) valid Journal.meter := by
  intro s _ t a x y u r R p
  cases t <;> simp [Journal.meter,p.1,Mail.anonymous,Deck.anon]

theorem journal_quiet :
    Quiet (journal sink) Journal.meter (Journal.mk y₀ []) :=
  ⟨by rintro _ _ ⟨_,v,_⟩;contradiction,rfl,rfl⟩

def Sink.Unique (sink : Sink X Y I K) :=
  ∀ u j v r R w p W, sink u j v r R → sink u j w p W →
    v = w ∧ r = p ∧ R = W

theorem Sink.Unique.logged (h : Sink.Unique sink) : Deck.Unique (logged sink) := by
  intro u t a x y v r R w p W l k
  obtain ⟨d,e,f⟩ := h _ _ _ _ _ _ _ _ l.2 k.2
  refine ⟨?_,e,f⟩
  have z := l.1.trans k.1.symm
  cases v;cases w
  congr

end Memo
end
end FastLDMI.Blocking.Route.Pipe
