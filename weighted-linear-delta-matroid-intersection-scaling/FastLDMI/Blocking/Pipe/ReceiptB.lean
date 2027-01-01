import FastLDMI.Blocking.Pipe.Deliver

/-! Lifting legitimate B instructions one at a time to the channel carrying their column tags. -/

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

theorem Clear.receive (g : Scheme (L \ S) H φ A) (h : Clear (L \ S) φ F₀ src)
    (e : followB mode A S L c src = .need get) (z : honest (L \ S) tk) :
    Clear (L \ S) φ (grant c (L \ S) F₀ (tk,toll φ tk)) (get tk) := by
  obtain ⟨d,v⟩ := supplied (c:=c) (φ:=φ) (F₀:=F₀) z
  have l := Clear.allowed (mode:=mode) (c:=c) g (h.grow d)
  rw [e] at l
  exact l tk v

theorem Clear.given (g : Scheme (L \ S) H φ A) (h : Clear (L \ S) φ F₀ src)
    (e : followB mode A S L c src = .give ep dst) :
    Clear (L \ S) φ F₀ dst := by
  have l := Clear.allowed (mode:=mode) (c:=c) g h
  rw [e] at l
  exact l

theorem ride_drop (g : Scheme (L \ S) H φ A) (h : Clear (L \ S) φ F₀ src)
    (z : ∀ tk ∈ sz, honest (L \ S) tk)
    (v : Ride (followB mode A S L c) src sz letters dst gas) :
    ∃ F, Ride (dropB mode A S L c) (F₀,src) (manifest (toll φ) sz) letters
      (F,dst) gas := by
  induction v generalizing F₀ with
  | stay => exact ⟨_,.stay⟩
  | take e _ ih =>
    simp only [List.forall_mem_cons] at z
    obtain ⟨F,l⟩ := ih (Clear.receive g h e z.1) z.2
    refine ⟨F,.take (drop_need h e) ?_⟩
    dsimp only
    rw [screened_honest h z.1]
    exact l
  | give e _ ih =>
    obtain ⟨F,l⟩ := ih (Clear.given g h e) z
    exact ⟨_,.give (drop_give h e) l⟩

theorem row_drop (g : Scheme (L \ S) H φ A) (h : Clear (L \ S) φ F₀ src)
    (z : ∀ tk ∈ sz, honest (L \ S) tk)
    (v : Row (followB mode A S L c) src sz letters hit gas) :
    Row (dropB mode A S L c) (F₀,src) (manifest (toll φ) sz) letters hit gas := by
  induction v generalizing F₀ with
  | wait e => exact .wait (drop_need h e)
  | take e _ ih =>
    simp only [List.forall_mem_cons] at z
    refine .take (drop_need h e) ?_
    dsimp only
    rw [screened_honest h z.1]
    exact ih (Clear.receive g h e z.1) z.2
  | give e _ ih => exact .give (drop_give h e) (ih (Clear.given g h e) z)
  | hit e v => exact .hit (drop_give h e) v

theorem fragment_drop (g : Scheme (L \ S) H φ A) (h : Clear (L \ S) φ F₀ src)
    (z : ∀ tk ∈ sz, honest (L \ S) tk)
    (v : Fragment (followB mode A S L c) src sz letters hit dst gas) :
    ∃ F, Fragment (dropB mode A S L c) (F₀,src) (manifest (toll φ) sz) letters
      hit (F,dst) gas := by
  cases hit with
  | false => exact ride_drop g h z v
  | true => exact ⟨∅,row_drop g h z v⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
