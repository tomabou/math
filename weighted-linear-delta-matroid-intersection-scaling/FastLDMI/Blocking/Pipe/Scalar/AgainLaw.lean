import FastLDMI.Blocking.Pipe.Scalar.SplitLaw

/-! The right child inherits exactly the left failure set. Loan repayment also follows from the local pivot data. -/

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

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

namespace Scalar
variable [Fintype X] {w : Zone I X K}
variable {st st₀ st₁ st₂ : List (Stroke I X K)} {out₀ out₁ out₂ : List (Reply I K)}
    {events : List (StageEvent I (Chit I X K) (Mail X I K) (Cursor I X K))}
    {word₀ word₁ word₂ : List (Mail X I K)}
variable {r₀ r₁ r₂ : Reply I K} {path path' : PathLog I X K}
    {flat : FlatLog I X K} {duel duel' : DuelLog I X K}
    {sides : Sides I}
variable {s₁' s₂' : Sides I} {data : ForkData I X K}
structure AgainLaw (L : Finset I) (loan : Option (X × X)) (k : I)
    (a b out : FullNotice X Y I K) (d : ForkData I X K)
    (sides : Sides I) (W : Finset I) (t : Sides I) : Prop extends Resumed loan k a b out where
  second : d.second sides W = t
  unwound : d.unwind L sides W (answerOf b) = answerOf out
  child : out.next.child = b.next.child

theorem link_answer :
    answerOf (notice.connect a₁ a₂) = Choice.attach a₁ a₂ (answerOf notice) := by
  cases notice with
  | mk next reply paid visits => cases reply <;> rfl

theorem link_child : (notice.connect a₁ a₂).next.child = notice.next.child := by
  cases notice with
  | mk next reply paid visits => cases reply <;> rfl

theorem job_again_law :
    AgainLaw L (loanB A (trim q₀) j₀.lane j₀.name k) k notice₁ notice₂
      (j₀.returnName A q₀ k (j₀.cont A L k W notice₁ notice₂))
      (sideData φ A j₀.lane j₀.name (q₀.spare.headD j₀.name) k)
      (jobSides j₀) W (jobSides (laterJob A S L c φ j₀ k t₁ t₂ W)) := by
  refine ⟨resumed_job,?_,?_,?_⟩
  · simp only [jobSides,laterJob,Job.second,sideData]
    split <;> rfl
  · simp only [sideData,Job.returnName]
    split
    · rfl
    rw [link_answer];rfl
  unfold Job.returnName
  split
  · rfl
  rw [link_child];rfl

theorem root_again_law :
    AgainLaw L (some (e,q.lender k)) k notice₁ notice₂
      ((q.cont L k W notice₁ notice₂).connect e (q.lender k))
      (topData ⟨q.a,q.b,q.x,q.y⟩ e k)
      (∅,∅) W (jobSides (q.second T φ k t₁ t₂ W)) := by
  refine ⟨resumed_root,rfl,?_,?_⟩
  · rw [link_answer];rfl
  rw [link_child];rfl

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
