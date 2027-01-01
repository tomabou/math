import FastLDMI.Blocking.Pipe.JumpProjection

/-! The rank-one combination precedes DFS. The combination is charged even on the zero-residue branch. -/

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

def fee (c : Machine I X) (s : Tape X I K Y) (a b : X) :=
  (decide (slope c.row c.H (s.book.val a) (s.book.val b) ≠ 0)).toNat

def flatFee (c : Machine I X) (s : Tape X I K Y) (a b : X) :=
  if spot c.row c.H (s.book.val a) = none then fee c s b a else fee c s a b

theorem fee_one : fee c s₀ a₁ a₂ ≤ 1 := by unfold fee;cases (decide (slope c.row c.H (s₀.book.val a₁) (s₀.book.val a₂) ≠ 0)) <;> decide

theorem flatFee_one : flatFee c s₀ a₁ a₂ ≤ 1 := by unfold flatFee;split <;> exact fee_one

theorem prepare_project (p : Prepare c L (logged sink) q₀ a₁ a₂ q₁ ans R tree)
    (parent : TaskB I X K) (mode : Bool) :
    Pass (followB mode A S L c) mode c
      (.flat parent (trim q₀) a₁ a₂) (.confirm parent (trim q₁) ∅)
      [] q₀.child.log q₁.child.log ans.isSome R (3*tree.splits+5) (fee c q₀ a₁ a₂) := by
  unfold fee
  have z : c.delta (trim q₀) a₁ a₂ = c.delta q₀ a₁ a₂ := rfl
  cases p with
  | stop h =>
    have w : flatB L c parent (trim q₀) a₁ a₂ = .confirm parent (trim (q₀.attach a₁ a₂ ∅)) ∅ := by
      simp only [flatB,z,h,if_true,trim_attach]
    refine (Pass.combine (src:=Cursor.flat parent (trim q₀) a₁ a₂)
      (drv:=followB mode A S L c) (a:=slope c.row c.H (q₀.book.val a₁) (q₀.book.val a₂))
      (by rw [followB,w];rfl) Pass.stay).relax (Subset.refl _) (by simp [Lane.Tree.splits]) le_rfl
  | @lift e μ s p R t h n g =>
    have l := submit_project (A:=A) (S:=S) g parent false mode (.tie a₁ a₂ .stop)
    have e₀ : (trim q₀).spare = e::μ := n
    have w : flatB L c parent (trim q₀) a₁ a₂ =
        launchB parent (trim (c.load q₀ a₁ a₂ e μ)) false none a₁ e (.tie a₁ a₂ .stop) := by
      simp [flatB,z,h,e₀]
    have k := l.next (dst:=.pop parent (trim (s.blend a₁ a₂ e ans)) false e .stop) (by
      intro m
      cases ans with
      | some => contradiction
      | none => simp only [Tape.blend,trim_attach];rfl)
    have j := k.next (dst:=.confirm parent (trim (s.blend a₁ a₂ e ans)) ∅) (fun _ => rfl)
    have q : (s.blend a₁ a₂ e ans).child = s.child := by cases ans <;> rfl
    rw [q]
    have k₀ : (c.load q₀ a₁ a₂ e μ).child = q₀.child := by unfold Machine.load;dsimp only;split <;> rfl
    rw [k₀] at j
    refine (Pass.combine (src:=Cursor.flat parent (trim q₀) a₁ a₂)
      (a:=slope c.row c.H (q₀.book.val a₁) (q₀.book.val a₂))
      (by rw [followB,w];rfl) j).relax (Subset.refl _) (by omega) le_rfl

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
