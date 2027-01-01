import FastLDMI.Blocking.Pipe.ReceiptB

/-! A delivered packet and all its post-header steps respect the restricted matrix. -/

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

theorem item_drop (g : Scheme (L \ S) H φ A)
    (z : ∀ tk ∈ sz, honest (L \ S) tk)
    (v : Fragment (followB mode A S L c) (.idle φ m) (.item j skip :: sz)
      letters hit dst gas) :
    ∃ F, Fragment (dropB mode A S L c) (F₀,.idle φ m)
      (manifest (toll φ) (.item j skip::sz)) letters hit (F,dst) gas := by
  have e : followB mode A S L c (.idle φ m) = .need (ingest φ m) := rfl
  have h : Clear (L \ S) φ (grant c (L \ S) F₀ (.item j skip,none)) (ingest φ m (.item j skip)) := by
    cases skip with
    | false => trivial
    | true => exact ⟨rfl,trivial,trivial⟩
  have t : ∃ d, gas = Bill.tick.join d ∧
      Fragment (followB mode A S L c) (ingest φ m (.item j skip)) sz letters hit dst d := by
    cases hit with
    | false =>
      rw [fragment_false] at v
      cases v with
      | take w u =>
        rw [e] at w
        cases w
        exact ⟨_,rfl,u⟩
      | give w => rw [e] at w;contradiction
    | true =>
      rw [fragment_true] at v
      cases v with
      | take w u =>
        rw [e] at w
        cases w
        exact ⟨_,rfl,u⟩
      | give w => rw [e] at w;contradiction
  obtain ⟨d,rfl,u⟩ := t
  obtain ⟨F,w⟩ := fragment_drop g h z u
  exact ⟨_,Fragment.need (drop_need (φ:=φ) trivial e) w⟩

def Sent (A : I → I → K) (T : Finset I) (c : Machine I X) (φ : I → I)
    (z : X → X) (j : Packet I X K) (sz : List (Chit I X K)) (hit : Bool)
    (ψ : I → I) (v : X → X) :=
  ∃ a, Fragment (cart (inspect A T c)) (.idle φ z) [j] (manifest (toll φ) sz)
    hit (.idle ψ v) a ∧
    a.columns = demands (toll φ) sz ∧ a.full = 0 ∧ a.ticks ≤ 1+3*sz.length

theorem sent_skip (h : z₀ j.a = z₀ j.b) :
    Sent A T c φ z₀ j [.item j false] false φ z₀ := by
  have l : Print (inspect A T c) (toll φ) (.notify φ z₀ j) [.item j false] 0
      (.idle φ z₀) 2 := .mark (by simp [inspect,h]) .stop
  obtain ⟨a,v,r,f,d⟩ := l.load
  exact ⟨_,Ride.take (f:=.notify φ z₀) rfl v,by simp [Bill.join,Bill.tick,r],
    by simp [Bill.join,Bill.tick,f],Nat.add_le_add_left (by omega) 1⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
