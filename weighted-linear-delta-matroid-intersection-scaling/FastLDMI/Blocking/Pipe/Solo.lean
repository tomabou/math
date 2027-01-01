import FastLDMI.Blocking.Pipe.JoinDrivers

/-! A single certified receiving event decomposes into the two actual projected processors, coupled by their exact shared tag sequence. -/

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

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

theorem solo (h : Keeps A (L \ S) c b.forecast U)
    (v : Receive A S L c (logged sink) b j a)
    (f : Covered c.base (L \ S) U a.paid) (mode : Bool) :
    Duet A S L c mode b [j] a U ∧
      (wins a.reply = false → Keeps A (L \ S) c a.final.forecast U) := by
  cases v with
  | skip g => exact ⟨gate_duet g,fun _ => h⟩
  | @call t p g z v =>
    have w : Turn (followB mode A S L c) mode c
        ⟨b.forecast,.root j,.stop⟩ (j.start b.tape) t p :=
      project_compare v mode .stop
    obtain ⟨sz,s,k⟩ := w
    have u := z.here h.1
    have r : Covered c.base (L \ S) U p.paid := f
    obtain ⟨d,l⟩ := s.bound (z.distinct h.1)
    have o := offer_active g (echo_ask h.1 z) s
    obtain ⟨a,j₀,i,a₀,a₁⟩ := advance_front (A:=A) (b:=b) (notice:=p) o
    have b₀ := advance_rear (b:=b) (j:=j) (notice:=p) (tree:=t) k
    refine ⟨⟨_,_,j₀,?_,a₀,a₁,?_,?_⟩,?_⟩
    · rw [i,item_free]
      exact l.trans (kept h r u)
    · change ( _ :: sz).length ≤ 1 + part t p.paid
      rw [List.length_cons];omega
    · refine b₀.relax (Subset.refl _) ?_ d
      change 1 + (budgetB sz p.visits + 1) ≤ 12 * (_ :: sz).length + 8*1 + 3*p.visits
      unfold budgetB;rw [List.length_cons];omega
    intro e
    change wins p.reply = false at e
    cases m : p.reply with
    | win π => rw [m] at e;contradiction
    | loss W =>
      have x : t.visited ⊆ p.paid := v.retired m
      simp only [Receiver.advance,m]
      exact onward h r x u

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
