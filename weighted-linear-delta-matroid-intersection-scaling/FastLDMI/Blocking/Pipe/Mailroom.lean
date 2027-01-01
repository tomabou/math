import FastLDMI.Blocking.Pipe.Separation

/-! The certified data on a channel, and the two possible reasons for a packet endpoint to be present. -/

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

def tagged (ms : List (Mail X I K)) (e : X) (x : I → K) :=
  ∃ j ∈ ms, j.mark e x

structure Mailroom (c : Machine I X) (A : I → I → K) (S L U : Finset I)
    (μ : List X) (p : Ports X) (budget n : ℕ) (Z : Finset X)
    (ms : List (Mail X I K)) : Prop where
  wire : Wiring c (L \ S) μ budget p
  slab : c.H ⊆ L \ S
  serial : Numbered ms 0 budget
  size : ms.countP Mail.anonymous + Z.card ≤ n
  extra : Disjoint Z ((L \ S).image c.ord)
  memo : ∀ e x, tagged ms e x → e ∈ Z ∨ ∃ i ∈ U, c.ord i = e ∧ A i = x
  val : ∀ e x y, tagged ms e x → tagged ms e y → x = y
  sent : ∀ e x, tagged ms e x → transmitted c (L \ S) μ e
  signal : ∀ j ∈ ms, Signal L j.y

inductive Inlet (c : Machine I X) (T : Finset I) (p : Ports X)
    (ms : List (Mail X I K)) : X → (I → K) → Prop where
  | named {a x} : tagged ms a x → Inlet c T p ms (p.rename c T a) x
  | bare {j} : j ∈ ms → j.tag = none → Inlet c T p ms (p.serial j.number) j.x

theorem Mailroom.endpoints (r : Mailroom c A S L U μ p budget n₁ Z ms)
    (h : mentioned (readMail p c S L ms) e x) :
    Signal L x ∧ Inlet c (L \ S) p ms e x := by
  obtain ⟨v,w,t⟩ := h
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp w
  obtain ⟨k,a⟩ := List.mem_filter.mp m
  rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine ⟨spot_lit (o:=c.row) (x:=j.x) (fun b => by rw [b] at a;contradiction),?_⟩
    change Inlet _ _ _ _ (j.left _ _ _) j.x
    cases n : j.tag with
    | none =>
      rw [Mail.left,n]
      exact .bare k n
    | some u =>
      rw [Mail.left,n]
      exact .named ⟨_,k,.inr ⟨n,rfl⟩⟩
  exact ⟨r.signal _ k,.named ⟨_,k,.inl ⟨rfl,rfl⟩⟩⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
