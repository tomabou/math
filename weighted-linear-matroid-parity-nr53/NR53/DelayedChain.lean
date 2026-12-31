import NR53.DelayedGood

/-! A trace can be replayed with a larger permission set. Ordered prefixes retain their timestamps and their vectors. -/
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

inductive Chain (R : Hubs D H) (A : Set I) (P : I → Prop) (u : Desk F H I) :
    Desk F H I → ℕ → Prop where
  | nil : Chain R A P u u 0
  | step {v w : Desk F H I} {r : ℕ} : Chain R A P u v r → Move R A P v w →
      Chain R A P u w (r+1)

theorem Move.mono (d : Move R A P u v) (e : A ⊆ B) : Move R B P u v := by
  cases d with
  | wake h q l a => exact .wake (e h) q l a
  | rise h p c t a g => exact .rise (e h) p c t a g
  | issue h p c t a => exact .issue (e h) p c t a

namespace Chain
variable (d : Chain R A P u v r)
include d

theorem trans (g : Chain R A P v w n) : Chain R A P u w (r+n) := by
  induction g with
  | nil => exact d
  | step _ l ih => exact ih.step l

theorem mono (e : A ⊆ B) : Chain R B P u v r := by
  induction d with
  | nil => exact .nil
  | step _ l ih => exact ih.step (l.mono e)

theorem good (b : Good E A P u) : Good E A P v := by
  induction d with
  | nil => exact b
  | step _ l ih => exact ih.follow l

theorem kept (c : u.L.used i) :
    v.L.used i ∧ v.L.v i = u.L.v i ∧ v.order i = u.order i := by
  induction d with
  | nil => exact ⟨c,rfl,rfl⟩
  | step _ l ih =>
    obtain ⟨a,h,g⟩ := ih
    refine ⟨l.used _ a,?_,?_⟩
    · cases l with
      | wake => exact h
      | rise => exact h
      | issue _ _ q _ _ => exact (Posted.same _ q a).trans h
    · cases l with
      | wake => exact g
      | rise => exact g
      | issue _ _ q _ _ => exact (stay q a).trans g

end Chain

end Delayed
end NR53.Skew.Hubs
