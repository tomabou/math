import FastLDMI.Blocking.Pipe.Scalar.RecoverSplit

/-! Parsing the charged cursor stream suffices to reconstruct every recursive lane visit, including terminal failure masks. -/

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
theorem visit_log
    (p : Visit A S L c (logged sink) φ ψ q₀ j₀ notice)
    (mode : Bool) (trail : TrailB I X K) :
    Recovers mode A S L c sink ψ (jobSides j₀)
      ⟨φ,Face.job j₀,trail⟩ q₀ j₀.tree notice := by
  induction p generalizing trail with
  | @skip s j u a R t g =>
    exact bypass_log (parent:=⟨φ,Face.job j,trail⟩) (sides:=jobSides j) (tr:=j.tree) g
  | @empty s j h w z => exact empty_log h w z
  | @flat s j e μ u a R t h w z n g => exact flat_job_log h w z n g
  | @win s j k t₁ t₂ p π h e v r ih =>
    have f := job_law (φ:=φ) (ψ:=ψ) (trail:=trail) (k:=k) (t₁:=t₁)
      (A:=A) (L:=L) (S:=S) h
    have a := ih (.first (Face.job j) k (loanB A (trim s) j.lane j.name k) trail)
    exact f.early a r e
  | @cont s j k t₁ t₂ p W b h e v r g ih jh =>
    have f := job_law (φ:=φ) (ψ:=ψ) (trail:=trail) (k:=k) (t₁:=t₁)
      (A:=A) (L:=L) (S:=S) h
    have a := ih (.first (Face.job j) k (loanB A (trim s) j.lane j.name k) trail)
    have d := jh (.second (Face.job j) k (loanB A (trim s) j.lane j.name k) t₁.visited trail)
    exact f.again a r d e (job_again_law (L:=L) (W:=W) (t₁:=t₁) (t₂:=t₂))

theorem compare_log
    (p : Compare A S L c (logged sink) φ ψ q₀ q notice)
    (mode : Bool) (trail : TrailB I X K) :
    Recovers mode A S L c sink ψ (∅,∅) ⟨φ,Face.arg q,trail⟩ q₀ q.tree notice := by
  cases p with
  | skip g =>
    exact bypass_log (parent:=⟨φ,Face.arg q,trail⟩) (sides:=(∅,∅)) (tr:=q.tree) g
  | flat h w g => exact flat_arg_log h w g
  | @win e μ k t₁ t₂ p π h w l v r =>
    have f := root_law (φ:=φ) (ψ:=ψ) (trail:=trail) (k:=k) (t₁:=t₁)
      (A:=A) (T:=L \ S) h l
    have a := visit_log v mode (.first (Face.arg q) k (some (e,q.lender k)) trail)
    exact f.early a r w
  | @cont e μ k t₁ t₂ p W b h w l v r g =>
    have f := root_law (φ:=φ) (ψ:=ψ) (trail:=trail) (k:=k) (t₁:=t₁)
      (A:=A) (T:=L \ S) h l
    have a := visit_log v mode (.first (Face.arg q) k (some (e,q.lender k)) trail)
    have d := visit_log g mode
      (.second (Face.arg q) k (some (e,q.lender k)) t₁.visited trail)
    exact f.again a r d w (root_again_law (L:=L) (W:=W) (t₁:=t₁) (t₂:=t₂))

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
