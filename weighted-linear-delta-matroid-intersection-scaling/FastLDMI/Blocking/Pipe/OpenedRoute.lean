import FastLDMI.Blocking.Pipe.CleanLeaf

/-! The two forms of binary comparison share an identical schedule. Temporary names are repaid only after the second child has failed. -/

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

def TaskB.first (q : TaskB I X K) (l : Face I X K) (k : I) (loan : Option (X × X)) :
    TaskB I X K :=
    ⟨q.φ,l,.first q.face k loan q.tail⟩

def TaskB.second (q : TaskB I X K) (A : I → I → K) (T : Finset I)
    (c : Machine I X) (k : I) (loan : Option (X × X)) (V : Finset I) : TaskB I X K :=
    ⟨q.φ,childB A T c q.φ k V q.face,.second q.face k loan V q.tail⟩

structure Opens (A : I → I → K) (T : Finset I) (c : Machine I X)
    (parent : TaskB I X K) (q₀ : FullTape X Y I K) (k : I)
    (loan : Option (X × X)) (left : Face I X K) (q₁ : FullTape X Y I K) : Prop where
  clean : Clean c q₀ parent.face.left (parent.face.right c)
  state : branchB A T c parent (trim q₀) k =
    .start (parent.first left k loan) (trim q₁)
  log : q₁.child.log = q₀.child.log

theorem job_open (h : Clean c q₀ j₀.name (j₀.peer c)) :
    Opens A (L \ S) c ⟨φ,Face.job j₀,trail⟩ q₀ k (loanB A (trim q₀) j₀.lane j₀.name k)
      (Face.job (initialJob A S L c φ ψ q₀ j₀ k t₁)) (j₀.load A q₀ k) := by
  refine ⟨h,?_,?_⟩
  · simp only [branchB,Face.job,initialJob,Job.load,Job.first,TaskB.first]
    split <;> try rfl
    rw [trim_write]
    rfl
  unfold Job.load
  split <;> rfl

theorem root_open (h : Clean c q₀ q.a q.b) (z : q₀.spare = e::μ) :
    Opens A T c ⟨φ,Face.arg q,trail⟩ q₀ k (some (e,q.lender k))
      (Face.job (q.first T φ ψ e k t₁)) (q.load q₀ e μ k) := by
  refine ⟨h,?_,rfl⟩
  have f : (trim q₀).spare = e::μ := z
  simp only [branchB,Face.arg,f,List.headD_cons,List.tail_cons,TaskB.first,Argument.load,trim_write]
  rfl

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
