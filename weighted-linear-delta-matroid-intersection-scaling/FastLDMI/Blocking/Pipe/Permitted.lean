import FastLDMI.Blocking.Pipe.Permission

/-! Permission transport across call, return, and repayment. The earlier color representative picked after a return is supplied by a preceding tag. -/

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

variable {F₀ F₁ : Finset I}

theorem clear_branch
    (h : Clear T φ F₀ (.branch parent m k)) :
    Clear T φ F₀ (branchB A T c parent m k) := by
  obtain ⟨⟨e,l,r⟩,v,w⟩ := h
  subst φ
  cases parent with
  | mk φ f tail =>
    cases f with
    | root j =>
      exact ⟨rfl,Armed.start w,l,v,w,r⟩
    | inner u a =>
      exact ⟨rfl,Armed.first l w,l,v,w,r⟩

theorem clear_after (g : Scheme T H φ A) (h : Clear T φ F₀ (.back (K:=K) ψ m trail V)) :
    Clear T φ F₀ (afterB A T c ψ m V trail) := by
  obtain ⟨e,n,r⟩ := h
  subst ψ
  cases trail with
  | stop => trivial
  | first f k u t =>
    obtain ⟨l,w,j,v⟩ := n
    refine ⟨rfl,?_,l,w,j,r,v⟩
    cases f with
    | root => exact Armed.follow g j w r
    | inner => exact Armed.second g l j w r
  | second f k u U t =>
    obtain ⟨l,w,j,p,v⟩ := n
    refine ⟨⟨rfl,l,v⟩,?_⟩
    simp only [marked,image_insert,image_union]
    exact insert_subset j (union_subset p r)

theorem under.choose (h : under T φ F₀ parent) :
    Clear T φ F₀ (chooseB c parent m a₁ a₂) := by
  unfold chooseB
  split
  · exact h.exit
  split
  · split <;> exact h
  exact h

theorem under.flat (h : under T φ F₀ parent) :
    Clear T φ F₀ (flatB L c parent m a₁ a₂) := by
  unfold flatB
  split
  · exact h.confirm
  exact h

theorem under.orient (h : under T φ F₀ parent) :
    Clear T φ F₀ (orientB c parent m a₁ a₂) := by
  unfold orientB
  split <;> exact h

theorem under.bottom (h : under T φ F₀ parent) :
    Clear T φ F₀ (bottomB L c parent m) := by
  unfold bottomB
  split
  · exact h.orient
  split
  · exact h.confirm
  exact h.orient

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
