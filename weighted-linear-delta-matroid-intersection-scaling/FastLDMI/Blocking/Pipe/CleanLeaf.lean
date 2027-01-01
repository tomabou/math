import FastLDMI.Blocking.Pipe.BypassTurn

/-! The clean leaf reads exactly one tag and may launch at most one nontrivial full transform. A blank screened input returns without allocating its temporary name. -/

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

theorem clean_leaf (h : Clean c q₀ parent.face.left (parent.face.right c))
    (l : Pass (followB mode A S L c) mode c
      (bottomB L c parent (trim q₀)) (.confirm parent (trim notice.next) ∅) []
      q₀.child.log notice.next.child.log (wins notice.reply) notice.paid
      (3*notice.visits+5) 1) :
    PreTurn (followB mode A S L c) mode c parent q₀ .leaf notice := by
  have g := Pass.nop (drv:=followB mode A S L c) (src:=.bottom parent (trim q₀)) rfl l
  have k := Pass.peek (drv:=followB mode A S L c) (src:=.read parent (trim q₀))
    (u:=.leaf) (p:=dig parent (trim q₀)) rfl g
  exact ⟨_,Screened.leaf,(clean_start h k).relax (Subset.refl _)
    (by simp only [List.length_singleton];omega) le_rfl⟩

theorem job_empty (h : Clean c q₀ j₀.name (j₀.peer c)) (w : j₀.tree = .leaf)
    (z : j₀.test c L = none) :
    PreTurn (followB mode A S L c) mode c ⟨φ,Face.job j₀,trail⟩ q₀ j₀.tree
      (j₀.empty q₀) := by
  rw [w]
  refine clean_leaf h ?_
  simp only [bottomB,Face.job,Job.test] at z ⊢
  rw [if_pos z]
  exact Pass.stay.relax (Subset.refl _) (Nat.zero_le _) (Nat.zero_le _)

theorem job_leaf (h : Clean c q₀ j₀.name (j₀.peer c)) (w : j₀.tree = .leaf)
    (z : j₀.test c L ≠ none) (e₀ : q₀.spare = e :: μ)
    (v : FlatRun c L (logged sink) (j₀.wipe q₀ e μ) e (j₀.peer c) q₁ ans R tree) :
    PreTurn (followB mode A S L c) mode c ⟨φ,Face.job j₀,trail⟩ q₀ j₀.tree
      (j₀.returned c q₁ ans R tree) := by
  rw [w]
  refine clean_leaf h ?_
  have l : (trim q₀).spare = e::μ := e₀
  have g := flat_project (A:=A) (S:=S) v ⟨φ,Face.job j₀,trail⟩ mode
  have f : wins (j₀.returned c q₁ ans R tree).reply = ans.isSome := by cases ans <;> rfl
  rw [f]
  unfold Job.test at z
  simp only [bottomB,Face.job,if_neg z,l,List.headD_cons,List.tail_cons]
  simp only [Job.wipe,trim_write] at g
  exact g.relax (Subset.refl _) le_rfl flatFee_one

theorem root_leaf (h : Clean c q₀ q.a q.b) (w : q.tree = .leaf)
    (v : FlatRun c L (logged sink) q₀ q.a q.b q₁ ans R tree) :
    PreTurn (followB mode A S L c) mode c ⟨φ,Face.arg q,trail⟩ q₀ q.tree
      (Notice.out q₁ q.b ans R tree) := by
  rw [w]
  refine clean_leaf h ?_
  have g := flat_project (A:=A) (S:=S) v ⟨φ,Face.arg q,trail⟩ mode
  have f : wins (Notice.out q₁ q.b ans R tree).reply = ans.isSome := by cases ans <;> rfl
  rw [f]
  exact g.relax (Subset.refl _) le_rfl flatFee_one

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
