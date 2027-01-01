import FastLDMI.Blocking.Pipe.Scalar.PathResult

/-! All changes at a flat question are determined by the single initial pulse and the exposed path subtree. -/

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
theorem load_book (s : FullTape X Y I K) :
    (c.load s a₁ a₂ e μ).book = FlatLog.loaded s.book a₂ e (c.delta s a₁ a₂)
      (decide (slope c.row c.H (s.book.val a₁) (s.book.val a₂) = 0)) := by
  simp only [Machine.load,FlatLog.loaded,decide_eq_true_eq]
  split <;> rfl

theorem prepare_log (p : Prepare c L (logged sink) q₀ a₁ a₂ q₁ ans R tree)
    (parent : TaskB I X K) (mode : Bool) :
    ∃ d : FlatLog I X K, d.valid ∧ d.won = ans.isSome ∧
      d.eval L c.ord q₀.book = (q₁.book,ans) ∧ Ribbon sink q₀.child q₁.child d.answers ∧
      Stitch mode A S L c (.flat parent (trim q₀) a₁ a₂) (.confirm parent (trim q₁) ∅)
        [] q₀.child.log q₁.child.log ans.isSome d.strokes := by
  have z : c.delta (trim q₀) a₁ a₂ = c.delta q₀ a₁ a₂ := rfl
  let α := slope c.row c.H (q₀.book.val a₁) (q₀.book.val a₂)
  cases p with
  | stop h =>
    have w : flatB L c parent (trim q₀) a₁ a₂ = .confirm parent (trim (q₀.attach a₁ a₂ ∅)) ∅ := by
      simp only [flatB,z,h,if_true,trim_attach]
    have l := Stitch.emit (mode:=mode) (A:=A) (S:=S) (L:=L) (c:=c)
      (src:=Cursor.flat parent (trim q₀) a₁ a₂)
      (via:=Cursor.confirm parent (trim (q₀.attach a₁ a₂ ∅)) ∅)
      (ep:=spend mode α) (by rw [followB,w];rfl) (Stitch.stay (o₀:=q₀.child.log))
    refine ⟨.stop a₁ a₂,trivial,rfl,rfl,.empty,?_⟩
    simp only [giveOut,flatOut,z,h,if_true,List.append_nil] at l
    exact l
  | @lift e μ s p R t h n g =>
    obtain ⟨d,a,m,v,r,l⟩ := submit_log (A:=A) (S:=S) g parent false mode (.tie a₁ a₂ .stop)
    have e₀ : (trim q₀).spare = e::μ := n
    have w : flatB L c parent (trim q₀) a₁ a₂ =
        launchB parent (trim (c.load q₀ a₁ a₂ e μ)) false none a₁ e (.tie a₁ a₂ .stop) := by
      simp [flatB,z,h,e₀]
    have k := l.next (dst:=.pop parent (trim (s.blend a₁ a₂ e ans)) false e .stop) (by
      intro a
      cases ans with
      | some => contradiction
      | none => simp only [Tape.blend,trim_attach];rfl)
    have j := k.next (dst:=.confirm parent (trim (s.blend a₁ a₂ e ans)) ∅) (fun _ => rfl)
    have q : (s.blend a₁ a₂ e ans).child = s.child := by cases ans <;> rfl
    rw [q]
    have k₀ : (c.load q₀ a₁ a₂ e μ).child = q₀.child := by
      unfold Machine.load;dsimp only;split <;> rfl
    rw [k₀] at j r
    refine ⟨.lift a₁ a₂ e (c.delta q₀ a₁ a₂) (decide (α = 0)) d,a,m,?_,r,?_⟩
    · rw [FlatLog.eval,← load_book (μ:=μ),v]
      cases ans <;> rfl
    have g := Stitch.emit (ep:=spend mode α) (src:=Cursor.flat parent (trim q₀) a₁ a₂)
      (by rw [followB,w];rfl) j
    simp only [giveOut,flatOut,z,h,if_false,e₀,List.headD_cons] at g
    exact g

end Scalar
end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
