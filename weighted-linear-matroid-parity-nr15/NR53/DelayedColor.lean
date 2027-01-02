import NR53.DelayedChain
import NR53.DelayedClosed

/-! Side and price are preserved by the whole delayed scan, including a correction whose passive axis later becomes active. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}
variable {u v w : Desk F H I} {r : ℕ}

variable {C : Type} {γ : I → C} {π : C → C} {q₀ : C}

theorem color_start (R : Hubs D H) (γ : I → C) : Colored γ R.blank Posted.nil :=
  ⟨fun _ _ t => False.elim (t rfl),fun _ t => False.elim t⟩

theorem color_merge {d : I → Prop} (c : Colored γ M L) : Colored γ (merge M a d) L := by
  refine ⟨fun k => ?_,c.posted⟩
  rw [merge];split
  · exact c.entry a
  · exact c.entry k

theorem color_shade (c : Colored γ M L) : Colored γ (shade R M) L := by
  refine ⟨fun k i h => c.entry k i ?_,c.posted⟩
  intro t
  exact h (by simp [shade,t])

theorem color_notice (c : Colored γ M L) (g : Graded D.B γ π) (e : Function.Involutive π)
    (b : MonoRow γ q₀ D.c) (h : First D L σ i t x) : MonoRow γ (γ i) x := by
  have f := h.hit
  rcases h.issued with ⟨_,rfl⟩|⟨j,p,_,rfl⟩
  · rwa [b _ f]
  have d := (c.posted _ p).through g e
  rwa [d _ f]

theorem Move.color (d : Move R A P u v) (c : Colored γ u.M u.L)
    (g : Graded D.B γ π) (e : Function.Involutive π) (b : MonoRow γ q₀ D.c) :
    Colored γ v.M v.L := by
  cases d with
  | @wake i t x _ _ _ h =>
    refine ⟨fun k => ?_,c.posted⟩
    simp only [Desk.wakeAt,Delayed.wake]
    split
    · exact color_notice c g e b h
    · exact c.entry _
  | rise => exact color_merge c
  | @issue i a _ _ _ _ _ =>
    simp only [Desk.addAt,finish]
    split
    · exact color_merge (c.extend R i)
    · exact c.extend R i

theorem Chain.color (d : Chain R A P u v r) (c : Colored γ u.M u.L)
    (g : Graded D.B γ π) (e : Function.Involutive π) (b : MonoRow γ q₀ D.c) :
    Colored γ v.M v.L := by
  induction d with
  | nil => exact c
  | step _ t h => exact t.color h g e b

end Delayed
end NR53.Skew.Hubs
