import FastLDMI.Blocking.Pipe.AdmittedStep

/-! All direct matrix arguments of B may be restricted to the previously delivered columns. This statement concerns the split test and vector constructions. Tape-resident references are represented separately. -/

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

def restricted (F : Finset I) (A : I → I → K) (j : I) :=
  if j ∈ F then A j else 0

theorem restricted_in {j : I} (h : j ∈ F₀) : restricted F₀ A j = A j :=
  if_pos h

theorem pass_first (h : Armed T φ F₀ sl) (m : φ k ∈ F₀) :
    Lane.first T φ (restricted F₀ A) sl k = Lane.first T φ A sl k := by
  simp only [Lane.first,Lane.pair,restricted_in h.peer,restricted_in m]

theorem limited_branch (h : Clear T φ F₀ (.branch parent m k)) :
    weight (restricted F₀ A) k parent.face = weight A k parent.face ∧
    branchB (restricted F₀ A) T c parent m k = branchB A T c parent m k := by
  obtain ⟨⟨e,l,r⟩,v,w⟩ := h
  subst φ
  cases parent with
  | mk φ face h =>
    cases face with
    | root => exact ⟨rfl,rfl⟩
    | inner sl a =>
      have y : Armed T φ F₀ sl := l
      simp only [weight,branchB,Job.load,Job.first,Face.job,loanB,
        restricted_in y.peer,pass_first y w]
      exact ⟨trivial,trivial⟩

theorem limited_after (h : Clear T φ F₀ (.back ψ m trail U)) :
    afterB (restricted F₀ A) T c ψ m U trail = afterB A T c ψ m U trail := by
  obtain ⟨e,r,u⟩ := h
  subst ψ
  cases trail with
  | stop | second => rfl
  | first f k z h =>
    obtain ⟨s,v,w,d⟩ := r
    cases f with
    | root => rfl
    | inner sl a =>
      have y : Armed T φ F₀ sl := s
      simp only [afterB,childB,Lane.second,restricted_in y.peer,pass_first y w]

theorem Clear.local (h : Clear (L \ S) φ F₀ src) :
    followB mode (restricted F₀ A) S L c src = followB mode A S L c src := by
  cases src with
  | branch =>
    obtain ⟨l,r⟩ := limited_branch (c:=c) (A:=A) h
    rw [followB,l,r];rfl
  | back => rw [followB,limited_after (A:=A) (c:=c) h];rfl
  | _ => rfl

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
