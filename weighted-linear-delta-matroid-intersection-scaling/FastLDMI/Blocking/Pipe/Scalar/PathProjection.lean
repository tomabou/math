import FastLDMI.Blocking.Pipe.Scalar.PathSignals

/-! Reconstruct exactly the chronological DFS choices, including the use of a failure mask on resumption. -/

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
theorem walk_log
    (p : Deck.Walk (layout c listed e) L (logged sink) b₀ J₀ tag x b₁ J₁ ans R tree)
    (parent : TaskB I X K) (skip mode : Bool) (hook : Hook I X K) :
    ∃ d : PathLog I X K, d.valid ∧ d.won = ans.isSome ∧
      d.eval L c.ord b₀ = (b₁,ans) ∧ Ribbon sink J₀ J₁ d.answers ∧
      Stitch mode A S L c
        (.walk parent (partTape b₀ J₀ listed μ) skip e tag x hook)
        (.pop parent (partTape b₁ J₁ listed μ) skip e hook)
        [] J₀.log J₁.log ans.isSome d.strokes := by
  induction p generalizing hook with
  | done v h =>
    refine ⟨.leaf e _,trivial,?_,rfl,.one h,ink_leaf v h⟩
    rename_i b s t x u r R
    cases r <;> rfl
  | @win b v s tag x t i ans R u h g ih =>
    obtain ⟨d,a,w,k,r,j⟩ := ih (.resume ((layout c listed e).which b i) tag x hook)
    refine ⟨.cut e i ((layout c listed e).which b i) d,⟨a,w⟩,rfl,?_,r,
      ink_jump h (j.stop _)⟩
    rw [PathLog.eval,k]
    rfl
  | @loss b v z s tag x t w i ans R U u y h g k ih jh =>
    obtain ⟨d,a,m,f,r,j⟩ := ih (.resume ((layout c listed e).which b i) tag x hook)
    obtain ⟨d',a',m',f',r',j'⟩ := jh hook
    rw [trim_resume] at j'
    have q : Stitch mode A S L c
        (.pop parent (partTape v t listed μ) skip e
          (.resume ((layout c listed e).which b i) tag x hook))
        (.pop parent (partTape z w listed μ) skip e hook)
        [] t.log w.log ans.isSome d'.strokes := Stitch.pass rfl j'
    refine ⟨.resume e i ((layout c listed e).which b i) d d',⟨a,m,a'⟩,m',?_,
      r.chain r',ink_jump h (j.chain q)⟩
    rw [PathLog.eval,f]
    exact f'

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
