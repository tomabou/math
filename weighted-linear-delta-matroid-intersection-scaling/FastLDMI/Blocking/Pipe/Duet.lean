import FastLDMI.Blocking.Pipe.AskBlock

/-! Two drivers and a charger share a common intermediate stream. A live provisional representative of an already charged root never leaves the original charged set. -/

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

abbrev FullReceiver (X Y I K : Type) := Receiver X I K (Journal X Y I K)
abbrev FullArrival (X Y I K : Type) := Arrival X I K (Journal X Y I K)

def front (b : FullReceiver X Y I K) := Front.idle (K:=K) b.forecast b.gate
def rear (b : FullReceiver X Y I K) := Cursor.idle b.forecast (trim b.tape)
def logB (b : FullReceiver X Y I K) := b.tape.child.log

def Duet (A : I → I → K) (S L : Finset I) (c : Machine I X)
    (mode : Bool) (b : FullReceiver X Y I K)
    (qs : List (Packet I X K)) (a : FullArrival X Y I K) (U : Finset I) :=
  ∃ sz da,
    Fragment (inspect (block c.H A) (L \ S) c) (front b) qs sz
      (wins a.reply) (front a.final) da ∧
    da.columns ⊆ U ∧ da.full = 0 ∧ da.ticks ≤ qs.length + 3*sz.length ∧
    sz.length ≤ qs.length + a.retained ∧
    Pass (followB mode A S L c) mode c (rear b) (rear a.final) sz
      (logB b) (logB a.final) (wins a.reply) a.paid
      (12*sz.length+8*qs.length+3*a.visits) a.retained

def Keeps (A : I → I → K) (T : Finset I) (c : Machine I X) (φ : I → I)
    (U : Finset I) : Prop :=
  Scheme T c.H φ A ∧ ∀ i ∈ c.H, c.base i ∈ U → φ i ∈ U

theorem onward (h : Keeps A T c φ U) (f : Covered c.base T U R)
    (v : V ⊆ R) (w : V ⊆ c.H) :
    Keeps A T c (over T φ V) U := by
  refine ⟨h.1.merge cluster_full,?_⟩
  intro i m d
  by_cases k : i ∈ cluster T φ V
  · have l := pin_minimal k
    obtain ⟨j,t,e⟩ := mem_image.mp (in_cluster.mp l.1).2
    rw [over,repaint,if_pos k,←l.fixed h.1 cluster_full,←e]
    exact h.2 _ (w t) (f _ (v t) (h.1.later (w t)))
  rw [over,repaint,if_neg k]
  exact h.2 i m d

theorem kept (h : Keeps A T c φ U) (f : Covered c.base T U R)
    (w : tree.visited ⊆ c.H) : (visible tree R).image φ ⊆ U := by
  refine image_subset_iff.mpr ?_
  intro i m
  obtain ⟨a,b⟩ := mem_inter.mp m
  exact h.2 i (w a) (f _ b (h.1.later (w a)))

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
