import FastLDMI.Blocking.Pipe.Alter

/-! If either endpoint has an earlier proxy, the original suffix subtree is bypassed. Both endpoints are restored when the dispatch returns. -/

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
variable [DecidableEq K]

def restorePair (s : Tape X I K Y) (L : Finset I) (a b : X)
    (p : Option (Plan I K)) :=
  wrap s.book L b (s.book.val b) (wrap s.book L a (s.book.val a) p)

inductive Relay (c : Machine I X) (L : Finset I) (step : Deck.Child X Y I K)
    (s : Tape X I K Y) (a b : X) :
    Tape X I K Y → Option (Plan I K) → Finset I → Lane.Tree I → Prop
  | run {u p R t} :
      c.proxy s b ≠ none →
      Submit c L step s (c.proxy s a) (c.replace s a) (c.replace s b) u p R t →
      Relay c L step s a b u (restorePair u L a b p) R t

theorem Ready.listed (u : Ready A S L c okay s₀) (v : a₁ ∈ s₀.book.used)
    (n : c.proxy s₀ a₁ ≠ none) : c.replace s₀ a₁ ∈ s₀.listed := by
  have t := (u.replace v).2.2
  cases e : c.proxy s₀ a₁ with
  | none => exact (n e).elim
  | some a =>
    rw [e] at t
    change (c.proxy s₀ a₁).getD _ ∈ _
    rw [e];exact t.1

theorem relay (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (r : a₂ ∈ s₀.book.used)
    (n : c.proxy s₀ a₂ ≠ none) (a : X) :
    ∃ t p R tr, Relay c L step s₀ a a₂ t p R tr := by
  obtain ⟨t,p,R,tr,v⟩ := submit g u (u.listed r n) (c.proxy s₀ a) (c.replace s₀ a)
  exact ⟨_,_,_,_,.run n v⟩

theorem Relay.valid (g : Deck.Good A S L c.H okay step)
    (u : Ready A S L c okay s₀) (l : Names s₀.book a₁ x) (r : Names s₀.book a₂ y)
    (p : Relay c L step s₀ a₁ a₂ s₁ ans R tr) :
    Outcome A S L c okay s₀ s₁ a₁ a₂ x y ans R 0 := by
  cases p with
  | run n v =>
    have e := v.valid g u (u.listed r.1 n) ⟨(u.replace l.1).1,rfl⟩ ⟨(u.replace r.1).1,rfl⟩
    have q := e.replace u l
    unfold restorePair
    rw [(e.growth.names l).2,(e.growth.names r).2]
    exact (q.swap.replace u r).swap

end Memo
end
end FastLDMI.Blocking.Route.Pipe
