import NR53.PageReproduce
import NR53.RemapProgram

/-! A partition into nonempty intervals of repeated pivot uses. The same interval addresses can be used after renumbering the axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs
open Finset Nested Postorder Postorder.Split PartialMove Elim
variable {F : Type} [Field F] [DecidableEq F]
  {x : Work F} {d : Table} {a b i j k m n o r t : ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

def tip (d : Table) (k : ℕ) := cut d (k+1) - 1

structure Blocks (n : ℕ) (v : Mem ℕ) (d : Table) : Prop where
  zero : cut d 0 = 0
  last : cut d d.1 = n
  step : ∀ k < d.1, cut d k < cut d (k+1)
  same : ∀ k < d.1, ∀ a, cut d k ≤ a → a < cut d (k+1) → v a = v (tip d k)

namespace Blocks
variable {v : Mem ℕ} (g : Blocks n v d)
include g

theorem mono (h : a ≤ b) (z : b ≤ d.1) : cut d a ≤ cut d b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih => exact (ih (Nat.le_of_succ_le z)).trans (g.step _ z).le

theorem upper (h : k ≤ d.1) : cut d k ≤ n := (g.mono h le_rfl).trans_eq g.last
theorem lower (h : k < d.1) : cut d k ≤ tip d k := Nat.le_sub_one_of_lt (g.step k h)
theorem next (h : k < d.1) : tip d k + 1 = cut d (k+1) := Nat.sub_add_cancel (by
  have := g.step k h; omega)
theorem room (h : k < d.1) : tip d k < n := (g.next h).trans_le (g.upper h)
theorem ordered (h : a < b) (z : b < d.1) : tip d a < cut d b :=
  (g.next (h.trans z)).trans_le (g.mono h z.le)

theorem inside (h : o < n) : ∃ k < d.1, cut d k ≤ o ∧ o < cut d (k+1) := by
  by_contra! p
  have y (k) (z : k ≤ d.1) : cut d k ≤ o := by
    induction k with
    | zero => rw [g.zero];exact Nat.zero_le _
    | succ k ih => exact p k z (ih (Nat.le_of_succ_le z))
  exact h.not_ge (g.last ▸ y _ le_rfl)

theorem rename (u : Mem ℕ) {w : Mem ℕ} (e : ∀ o < n, w o = u (v o)) :
    Blocks n w d := by
  refine ⟨g.zero,g.last,g.step,fun k h o a b => ?_⟩
  rw [e o (b.trans_le (g.upper h)),e _ (g.room h),g.same k h o a b]

end Blocks

theorem from_update {y : Postorder.Job F} {lit : Mem Bool} {U : List (Fin y.width)}
    (h : Pages.ValidInput lit y U) :
    Blocks y.count (fun o => (y.newFlags o).1) (Pages.update lit y).1 := by
  let z := Pages.update lit y
  have w := h.result.1
  have q := w.partition
  refine ⟨q.zero,q.last.trans h.source.last,?_,?_⟩
  · intro k b
    rw [(q.walk _ b).add];omega
  intro k b o s t
  have y₀ : cut z.1 (k+1) = cut z.1 k + (len z.1 k + 1) := (q.walk _ b).add
  change cut z.1 k ≤ o at s
  change o < cut z.1 (k+1) at t
  have l (a) (r : a ≤ len z.1 k) := w.correct.pin k b a r
  have v := l (o - cut z.1 k) (by omega)
  rw [Nat.add_sub_of_le s] at v
  have u := l _ (le_refl _)
  have m : tip z.1 k = cut z.1 k + len z.1 k := by unfold tip;omega
  change (y.newFlags o).1 = (y.newFlags (tip z.1 k)).1
  rw [m]
  exact v.symm.trans u

end NR53.Contacts.Remap.Runs
