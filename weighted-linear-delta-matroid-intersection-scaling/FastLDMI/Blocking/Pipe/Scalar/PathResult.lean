import FastLDMI.Blocking.Pipe.Scalar.PathProjection

/-! Returning through a submit and a relay adds only fixed links and plan nodes. -/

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
theorem submit_log (p : Submit c L (logged sink) q₀ tag a₁ e q₁ ans R tree)
    (parent : TaskB I X K) (skip mode : Bool) (hook : Hook I X K) :
    ∃ d : PathLog I X K, d.valid ∧ d.won = ans.isSome ∧
      d.submit L c.ord a₁ e q₀.book = (q₁.book,ans) ∧
      Ribbon sink q₀.child q₁.child d.answers ∧
      Stitch mode A S L c
        (launchB parent (trim q₀) skip tag a₁ e hook)
        (.pop parent (trim q₁) skip e hook)
        [] q₀.child.log q₁.child.log ans.isSome d.strokes := by
  cases p with
  | @run b j p R t g =>
    obtain ⟨d,a,w,f,r,h⟩ := walk_log (c:=c) (listed:=q₀.listed) (e:=e)
      (S:=S) (A:=A) (μ:=q₀.spare) g parent skip mode (.tie a₁ e hook)
    have l : ((q₀.transfer b j).after a₁ e ans).child = j := by cases ans <;> rfl
    rw [l]
    refine ⟨d,a,w,?_,r,h.next ?_⟩
    · rw [PathLog.submit,f]
      cases ans <;> rfl
    intro v
    cases ans with
    | some => contradiction
    | none =>
      simp only [Tape.after,trim_attach]
      rfl

theorem relay_log (p : Relay c L (logged sink) q₀ a₁ a₂ q₁ ans R tree)
    (parent : TaskB I X K) (mode : Bool) :
    ∃ d : PathLog I X K, d.valid ∧ d.won = ans.isSome ∧
      d.relay L c.ord a₁ a₂ (c.replace q₀ a₁) (c.replace q₀ a₂) q₀.book = (q₁.book,ans) ∧
      Ribbon sink q₀.child q₁.child d.answers ∧
      Stitch mode A S L c (relayB c parent (trim q₀) a₁ a₂)
        (onExit parent (trim q₁) true)
        [] q₀.child.log q₁.child.log ans.isSome d.strokes := by
  cases p with
  | run h g =>
    obtain ⟨d,a,w,f,r,j⟩ := submit_log (S:=S) (A:=A) g parent true mode .stop
    have o : ∀ a, (restorePair q₁ L a₁ a₂ a).isSome = a.isSome := by intro a;cases a <;> rfl
    rw [o]
    refine ⟨d,a,w,?_,r,j.next (fun _ => rfl)⟩
    rw [PathLog.relay,f];rfl

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
