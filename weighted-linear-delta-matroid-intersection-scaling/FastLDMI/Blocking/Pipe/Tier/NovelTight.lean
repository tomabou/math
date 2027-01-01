import FastLDMI.Blocking.Pipe.Tier.NovelFork

/-! Refinement of Turn retaining the number of full-width residuals. -/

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

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
open Spool Conveyor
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

variable {fee₀ fee₁ fee₂ : ℕ}


variable {tree : Lane.Tree I}
def Tight (drv : DriveB I X K) (mode : Bool) (c : Machine I X)
    (parent : TaskB I X K) (q₀ : FullTape X Y I K) (tree : Lane.Tree I)
    (a : FullNotice X Y I K) (cost : ℕ) :=
  ∃ sz, Screened tree sz (wins a.reply) a.paid ∧
    Pass drv mode c (.start parent (trim q₀))
      (.back parent.φ (trim a.next) parent.tail tree.visited)
      sz q₀.child.log a.next.child.log (wins a.reply) a.paid (budgetB sz a.visits) cost

def TightEarly (drv : DriveB I X K) (mode : Bool) (c : Machine I X)
    (parent : TaskB I X K) (q₀ : FullTape X Y I K) (tree : Lane.Tree I)
    (a : FullNotice X Y I K) (cost : ℕ) :=
  ∃ sz, Screened tree sz (wins a.reply) (reward (wins a.reply) a.paid tree) ∧
    Pass drv mode c (.start parent (trim q₀))
      (.confirm parent (trim a.next) tree.visited)
      sz q₀.child.log a.next.child.log (wins a.reply) a.paid
      (12*sz.length+5+3*a.visits) cost

theorem close_tight (h : TightEarly (followB mode A S L c) mode c parent q₀ tree notice fee₀)
    (T U V : Finset I) (ψ : I → I) :
    Tight (followB mode A S L c) mode c parent q₀ tree
      ((notice.seal T ψ parent.face.left (parent.face.right c) U V).retire tree.visited) fee₀ := by
  obtain ⟨sz,sc,p⟩ := h
  cases notice with
  | mk next reply paid visits =>
    cases reply with
    | win π =>
      exact ⟨sz,sc,(p.full _).relax (Subset.refl _) (by
        simp [budgetB,Notice.retire,Notice.seal,Notice.confirm,cover]) le_rfl⟩
    | loss W =>
      let w := cluster T ψ (U ∪ W ∪ V)
      have g := p.next
        (dst:=.back parent.φ
          (trim (next.attach parent.face.left (parent.face.right c) w)) parent.tail tree.visited)
        (by intro;rw [trim_attach];rfl)
      exact ⟨sz,sc,g.relax subset_union_left (by
        simp [budgetB,Notice.retire,Notice.seal,Notice.confirm,cover]) le_rfl⟩

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

