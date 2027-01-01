import FastLDMI.Blocking.Pipe.Solo

/-! Chronological composition of a pair of streaming processors on the whole accepted packet prefix. -/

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

variable {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

variable {d : Link X I K} {p : Ports X} {width : ℕ}
    {result : Journal X (Receiver X I K d.Queue) I K}
    {rs' : List (Arrival X I K d.Queue)} {ans₀ : Arrival X I K d.Queue}

theorem Duet.cons (h : Duet A S L c mode b [j] a U)
    (l : wins a.reply = false)
    (v : Duet A S L c mode a.final qs a' U) :
    Duet A S L c mode b (j::qs) (a.cont a') U := by
  obtain ⟨s₁,d₁,k,u,f,n,w,p⟩ := h
  obtain ⟨s₂,d₂,i,r,g,m,z,q⟩ := v
  rw [l] at k p
  refine ⟨s₁++s₂,d₁.join d₂,Ride.more k i,union_subset u r,?_,?_,?_,?_⟩
  · simp [Bill.join,f,g]
  · simp only [List.length_cons,List.length_nil,List.length_append,Bill.join] at n m ⊢
    omega
  · simp only [List.length_cons,List.length_nil,List.length_append,Arrival.cont] at w z ⊢
    omega
  refine (p.cont q).relax (Subset.refl _) ?_ le_rfl
  simp only [List.length_cons,List.length_nil,List.length_append,Arrival.cont]
  omega

theorem duet (h : Keeps A (L \ S) c b.forecast U)
    (v : Stream A S L c (logged sink) b qs rs a)
    (f : Covered c.base (L \ S) U a.paid) (mode : Bool) :
    Duet A S L c mode b qs a U := by
  induction v with
  | nil =>
    refine ⟨[],Bill.empty,Ride.stay,empty_subset _,rfl,le_rfl,le_rfl,?_⟩
    exact Pass.stay
  | win z => exact (solo h z f mode).1
  | @more b j a W qs ys q₀ x r y ih =>
    obtain ⟨q,l⟩ := solo h x (fun _ m => f _ (mem_union_left _ m)) mode
    have w : wins a.reply = false := by rw [r];rfl
    exact q.cons w (ih (l w) (fun _ m => f _ (mem_union_right _ m)))

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
