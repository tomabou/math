import FastLDMI.Blocking.Pipe.SentB

/-! The emitted forecast word carries exactly the live prefix of requested columns, including at a winning cut. -/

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

theorem sent_active (h : z₀ j.a ≠ z₀ j.b)
    (p : Lane.Ask c.row T c.H φ A j.x j.y tree (cluster T φ tree.visited))
    (s : Screened tree sz hit R) :
    Sent A T c φ z₀ j (.item j true :: sz) hit (over T φ tree.visited) (fuse z₀ j.a j.b) := by
  obtain ⟨m,g⟩ := ask_print p (fuse z₀ j.a j.b) 2
  have l : Print (inspect A T c) (toll φ) (.notify φ z₀ j)
      (.item j true::word X K tree) 0 (.idle (over T φ tree.visited) (fuse z₀ j.a j.b)) m :=
    .mark (by simp [inspect,h] <;> rfl) g
  cases hit with
  | false =>
    rw [s.whole rfl]
    obtain ⟨a,u,r,f,d⟩ := l.load
    refine ⟨_,Ride.take (f:=.notify φ z₀) rfl u,by simp [Bill.join,Bill.tick,r],
      by simp [Bill.join,Bill.tick,f],?_⟩
    exact Nat.add_le_add_left (by omega) 1
  | true =>
    have w : Chit.item j true :: sz <+: .item j true :: word X K tree :=
      List.cons_prefix_cons.mpr ⟨rfl,s.prior⟩
    obtain ⟨a,u,r,f,d⟩ := l.part w (by simp)
    refine ⟨_,Row.take (f:=.notify φ z₀) rfl u,by simp [Bill.join,Bill.tick,r],
      by simp [Bill.join,Bill.tick,f],?_⟩
    exact Nat.add_le_add_left (by omega) 1

theorem advance_cart (h : Sent (block c.H A) (L \ S) c b.forecast b.gate j sz
    (wins notice.reply) (over (L \ S) b.forecast tree.visited) (fuse b.gate j.a j.b)) :
    ∃ a, Fragment (cart (inspect (block c.H A) (L \ S) c)) (front b) [j]
      (manifest (toll b.forecast) sz) (wins notice.reply)
      (front (b.advance (L \ S) j tree notice).final) a ∧
      a.columns = demands (toll b.forecast) sz ∧ a.full = 0 ∧ a.ticks ≤ 1+3*sz.length := by
  cases notice with
  | mk s r p n => cases r <;> exact h

def Headers (qs : List (Packet I X K)) (cgs : List (Cargo I (Chit I X K))) :=
  ∀ j b t, (Chit.item j b,t) ∈ cgs → j ∈ qs

def Carried (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (mode : Bool) (b : FullReceiver X Y I K)
    (qs : List (Packet I X K)) (a : FullArrival X Y I K) (U : Finset I) :=
  ∀ F₀, ∃ F₁ cgs da db ys,
    Fragment (cart (inspect (block c.H A) (L \ S) c)) (front b) qs cgs
      (wins a.reply) (front a.final) da ∧
    Fragment (dropB mode A S L c) (F₀,rear b) cgs ys
      (wins a.reply) (F₁,rear a.final) db ∧
    logB a.final = logB b ++ ys ∧
    da.columns ⊆ U ∧ db.columns ⊆ ordinary c a.paid ∧ da.full = 0 ∧
    (db.full ≤ if mode then a.retained else 0) ∧
    da.ticks + db.ticks ≤ 24*qs.length + 15*a.retained + 3*a.visits ∧
    Headers qs cgs

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
