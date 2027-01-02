import NR15.Flag.WharfSpec
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Wharf
open NR53 NR53.Phys NR53.Phys.Bands NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}

variable {I L : Type} [DecidableEq I] [DecidableEq L] 
    {n k t i j : ℕ} {d : I → Ledger F n L} {v : I → ℕ} {b : I}
    {u : Form F} {l m : I}

namespace Spec
variable (w : Spec u d v b k)
include w

theorem links (l : I) :
    (l = b ∧ hub u.2 (v l) = last u.2) ∨ (last u.2 < hub u.2 (v l)) := by
  rw [hub]
  split
  · rename_i r; exact .inl ⟨w.injective (r.1.trans w.chosen),rfl⟩
  exact .inr (w.lower.trans_le (w.lift l).1)

theorem first (i : Fin (d l).n) : arm u (v l) i.val < beginAt u.2 := by
  rw [arm]
  split
  · rename_i r
    have eq := w.injective (r.1.trans w.chosen)
    subst l
    exact Nat.add_lt_add_left (i.isLt.trans_le w.width) _
  have q := w.prior _ i
  unfold beginAt Zone.openAt Zone.start Zone.mark
  omega

theorem limits (i : Deck.Cells d) : addr u d v i < beginAt u.2 := by
  rcases i with ⟨l,_|i⟩
  · have y := (w.branch l).2
    change hub u.2 (v l) < pin u.2 + 2 + N u.2
    omega
  exact w.first i

theorem away (i : Deck.Cells d) : pin u.2 ≠ addr u d v i := by
  rcases i with ⟨l,_|i⟩
  · exact (w.branch l).2.ne'
  intro e
  exact w.pin_noise (e.symm ▸ show Zone.Quiet (N u.2) (addr u d v ⟨l,some i⟩) from w.quiet_arm i)

theorem apart (i : Fin (d l).n) (j : Fin (d m).n)
    (e : arm u (v l) i.val = arm u (v m) j.val) :
    l = m ∧ i.val = j.val := by
  have a := w.prior _ i
  have t := w.prior _ j
  unfold arm at e
  split at e <;> rename_i p <;> split at e <;> rename_i q
  · exact ⟨w.injective (p.1.trans q.1.symm),Nat.add_left_cancel e⟩
  · unfold copy Zone.start Zone.mark at e; omega
  · unfold copy Zone.start Zone.mark at e; omega
  exact w.disjoint l m i j e

theorem distinct : Function.Injective (addr u d v) := by
  rintro ⟨l,_|i⟩ ⟨m,_|j⟩ e
  · change (hub u.2 ∘ v) l = (hub u.2 ∘ v) m at e
    have h : l = m := w.branches e
    subst l; rfl
  · change hub u.2 (v l) = arm u (v m) j.val at e
    exact ((w.branch l).1 (e.symm ▸ w.quiet_arm j)).elim
  · change arm u (v l) i.val = hub u.2 (v m) at e
    exact ((w.branch m).1 (e ▸ w.quiet_arm i)).elim
  · obtain ⟨rfl,q⟩ := w.apart i j e
    obtain rfl := Fin.ext q
    rfl

end Spec
end NR15.Flag.Aux.Wharf
