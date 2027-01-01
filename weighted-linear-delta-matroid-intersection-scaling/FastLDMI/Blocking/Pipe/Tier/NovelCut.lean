import FastLDMI.Blocking.Pipe.Tier.NovelTight

/-! No residuals for a bypass, and a single possible residual at a flat. -/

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

theorem tight_bypass (p : Bypass c L (logged sink) q₀ parent.face.left
    (parent.face.right c) q₁ ans R tree) (tr : Lane.Tree I) :
    TightEarly (followB mode A S L c) mode c parent q₀ tr
      (Notice.out q₁ (parent.face.right c) ans R tree) 0 := by
  have h := Pass.nop (drv:=followB mode A S L c) (src:=.start parent (trim q₀)) rfl
    (bypass_project (A:=A) (S:=S) p parent mode)
  cases ans with
  | some plan =>
    exact ⟨[],Screened.skipped _,(h.full _).relax (Subset.refl _)
      (by simp only [Notice.out,List.length_nil];omega) le_rfl⟩
  | none =>
    have g := swallow_tree (A:=A) (S:=S) (L:=L) (c:=c) (mode:=mode) (parent:=parent)
      (m:=trim q₁) tr ∅ 0 q₁.child.log
    rw [union_empty] at g
    have k := h.cont g
    simp only [List.nil_append,union_empty] at k
    exact ⟨_,Screened.all tr subset_union_right,k.relax (Subset.refl _)
      (by simp only [Notice.out];omega) (Nat.zero_le _)⟩

theorem tight_leaf (h : Clean c q₀ parent.face.left (parent.face.right c))
    (l : Pass (followB mode A S L c) mode c
      (bottomB L c parent (trim q₀)) (.confirm parent (trim notice.next) ∅) []
      q₀.child.log notice.next.child.log (wins notice.reply) notice.paid
      (3*notice.visits+5) fee₀) :
    TightEarly (followB mode A S L c) mode c parent q₀ .leaf notice fee₀ := by
  have g := Pass.nop (drv:=followB mode A S L c) (src:=.bottom parent (trim q₀)) rfl l
  have k := Pass.peek (drv:=followB mode A S L c) (src:=.read parent (trim q₀))
    (u:=.leaf) (p:=dig parent (trim q₀)) rfl g
  exact ⟨_,Screened.leaf,(clean_start h k).relax (Subset.refl _)
    (by simp only [List.length_singleton];omega) le_rfl⟩

theorem tight_root (h : Clean c q₀ q.a q.b) (w : q.tree = .leaf)
    (v : FlatRun c L (logged sink) q₀ q.a q.b q₁ ans R tree) :
    TightEarly (followB mode A S L c) mode c ⟨φ,Face.arg q,trail⟩ q₀ q.tree
      (Notice.out q₁ q.b ans R tree) (flatFee c q₀ q.a q.b) := by
  rw [w]
  refine tight_leaf h ?_
  have g := flat_project (A:=A) (S:=S) v ⟨φ,Face.arg q,trail⟩ mode
  have f : wins (Notice.out q₁ q.b ans R tree).reply = ans.isSome := by cases ans <;> rfl
  rw [f]
  exact g.relax (Subset.refl _) le_rfl le_rfl

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

