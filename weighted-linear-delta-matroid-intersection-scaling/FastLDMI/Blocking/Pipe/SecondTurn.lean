import FastLDMI.Blocking.Pipe.BranchTurn

/-! With a failed first child, exactly one pop transfers control to the second. A second failure returns the borrowed label and joins the two finite visited sets. -/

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
omit [Fintype I]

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

variable {right left : Face I X K}

structure Resumed (loan : Option (X × X)) (k : I)
    (a b out : FullNotice X Y I K) : Prop where
  same : wins out.reply = wins b.reply
  restore : wins b.reply = false → trim out.next = repay (trim b.next) loan
  log : out.next.child.log = b.next.child.log
  paid : insert k (a.paid ∪ b.paid) ⊆ out.paid
  visits : out.visits = a.visits + b.visits

theorem Opens.again (h : Opens A (L \ S) c parent q₀ k loan left q₁)
    (a : Turn (followB mode A S L c) mode c
      (parent.first left k loan) q₁ t₁ notice₁) (r : notice₁.reply = .loss W)
    (b : Turn (followB mode A S L c) mode c
      (parent.second A (L \ S) c k loan t₁.visited) notice₁.next t₂ notice₂)
    (u : tree = .fork k t₁ t₂)
    (v : Resumed loan k notice₁ notice₂ notice) :
    PreTurn (followB mode A S L c) mode c parent q₀ tree notice := by
  obtain ⟨xs,i,p⟩ := a
  obtain ⟨ys,j,w⟩ := b
  rw [r] at i p
  subst tree
  have f := p.next (dst:=.start (parent.second A (L \ S) c k loan t₁.visited) (trim notice₁.next))
    (fun _ => rfl)
  have l := w.next (dst:=.confirm parent (trim notice.next)
      (Lane.Tree.fork k t₁ t₂).visited) (by
    intro e
    rw [v.restore e]
    rfl)
  have q := h.pass (f.cont l)
  have y : Screened (.fork k t₁ t₂) (.fork k :: (xs++ys)) (wins notice₂.reply)
      (insert k (notice₁.paid ∪ notice₂.paid)) :=
    i.both j (mem_insert_self ..)
      (subset_union_left.trans (subset_insert ..)) (subset_union_right.trans (subset_insert ..))
  refine ⟨.fork k :: (xs++ys),?_,?_⟩
  · rw [v.same];exact y.extend (v.paid.trans (reward_sub ..))
  rw [v.same,v.log,v.visits]
  refine q.relax ((subset_insert ..).trans v.paid) ?_ ?_
  · simp only [budgetB,List.length_cons,List.length_append]
    omega
  simp only [List.length_cons,List.length_append];omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
