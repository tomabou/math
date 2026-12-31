import NR53.ReserveGather
import NR53.ReserveGatherCost

/-! Side selection, replacement and opposite-side computation all use a bounded number of primitives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}

open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}
variable {D' D'' : I → Ids} {S₁ S₂ : I → Station F} {Y₀ : I → Climber F}
variable {E₀ : I → Agenda} {U : I → Bins} {u₁ : X → Bins} {e₁ : X → Agenda}
  {b₁ : X → Mem Bool} {C : I → Config F} {L : I → ℕ}
variable {W W' : I → Queue F} {P : I → Policy F} {w₂ : X → Queue F}
  {p₂ : X → Policy F} {h₁ : X → Header}
variable {c₂ : X → Config F} {r₂ s₂ : X → Mem ℕ} {A₁ A₂ : I → Mem ℕ}
variable {v₂ v₃ : X → Pin} {h₂ : X → Inbox} {e₂ : X → Reserve.Event}
  {H₁ H₂ : I → Inbox} {E₁ : I → Reserve.Event} {S₃ : I → Pin}
variable {J₁ J₂ : I → Shelf} {B₁ : I → Bool} {v₄ : X → Shelf} {l₂ : X → ℕ}
variable {Y₁ Y₂ : I → Sides} {v₅ : X → Sides} {b₂ : X → Bool}

theorem fixed_side (s : Fixed F v₅) (b : Fixed F b₂) :
    Fixed F (fun x => sideAt (v₅ x) (b₂ x)) := b.branch s.fst s.snd

theorem fixed_putSide (s : Fixed F v₅) (b : Fixed F b₂) (u : Fixed F v₄) :
    Fixed F (fun x => putSide (v₅ x) (b₂ x) (v₄ x)) :=
  b.branch (u.pair s.snd) (s.fst.pair u)

theorem fixed_across (p : Fixed F c₂) (i : Fixed F i₁) :
    Fixed F (fun x => across (c₂ x) (i₁ x)) := (i.lt p.snd.fst).neg

theorem fixed_emptySides : Fixed F (fun _ : X => emptySides) :=
  fixed_blank.pair fixed_blank

end NR53.Reserve
