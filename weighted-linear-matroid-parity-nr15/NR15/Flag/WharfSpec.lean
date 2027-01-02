import NR15.Flag.WharfBase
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

def addr (u : Form F) (d : I → Ledger F n L) (v : I → ℕ) (a : Deck.Cells d) : ℕ :=
  extra (hub u.2 (v a.1)) (fun j => arm u (v a.1) j.val) a.2

def loc (u : Form F) (d : I → Ledger F n L) (v : I → ℕ) (a : Deck.Cells d) : ℕ :=
  extra (Zone.physical (N u.2) (v a.1)) (fun j => arm u (v a.1) j.val) a.2

structure Spec (u : Form F) (d : I → Ledger F n L) (v : I → ℕ) (b : I) (k : ℕ) : Prop where
  chosen : center u.2 = v b
  injective : Function.Injective v
  birth : ∃ t, base u.2 = Zone.base (N u.2) t k
  lower : last u.2 < base u.2
  private_pin : last u.2 ≠ 0 → ¬Zone.Quiet (N u.2) (last u.2)
  range : ∀ i, Epoch.raw u.2.1 (v i) < 3*N u.2
  unique : Function.Injective (Epoch.raw u.2.1 ∘ v)
  width : (d b).n ≤ N u.2
  prior : ∀ i (j : Fin (d i).n), live u (v i) j.val < base u.2
  disjoint : ∀ i m, ∀ (j : Fin (d i).n) (l : Fin (d m).n),
    live u (v i) j.val = live u (v m) l.val → i = m ∧ j.val = l.val
  quiet : ∀ i (j : Fin (d i).n), Zone.Quiet (N u.2) (live u (v i) j.val)
  held : last u.2 ≠ 0 → ∀ j : Fin (d b).n, live u (v b) j.val ∈ Zone.arms (N u.2) k
  other : ∀ i, i ≠ b → ∀ j : Fin (d i).n, live u (v i) j.val ∉ Zone.arms (N u.2) k

namespace Spec
variable (w : Spec u d v b k)
include w

theorem pin_noise : ¬Zone.Quiet (N u.2) (pin u.2) := by
  obtain ⟨t,e⟩ := w.birth
  exact Zone.noise e (Nat.le_add_right _ _) (Nat.lt_add_of_pos_right (by decide : 0 < 2))

theorem lift (l : I) : base u.2 ≤ base u.2 + Epoch.raw u.2.1 (v l) ∧
    base u.2 + Epoch.raw u.2.1 (v l) < pin u.2 :=
  ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (w.range l) _⟩

theorem branch (l : I) : ¬ Zone.Quiet (N u.2) (hub u.2 (v l)) ∧
    hub u.2 (v l) < pin u.2 := by
  have a := w.lift l
  rw [hub]
  split
  · rename_i m; exact ⟨w.private_pin m.2,w.lower.trans_le ((w.lift l).1.trans a.2.le)⟩
  obtain ⟨t,e⟩ := w.birth
  exact ⟨Zone.noise e a.1 (a.2.trans (Nat.lt_add_of_pos_right (by decide : 0 < 2))),a.2⟩

theorem branches : Function.Injective (hub u.2 ∘ v) := by
  intro l m e
  simp only [Function.comp_apply,hub] at e
  split at e <;> rename_i r <;> split at e <;> rename_i g
  · exact w.injective (r.1.trans g.1.symm)
  · exact (w.lower.not_ge (e.symm ▸ (w.lift m).1)).elim
  · exact (w.lower.not_ge (e ▸ (w.lift l).1)).elim
  exact w.unique (Nat.add_left_cancel e)

theorem for_others (h : l ≠ b) (j : ℕ) : arm u (v l) j = live u (v l) j := by
  rw [arm,ite_eq_right]
  exact fun m => h (w.injective (m.1.trans w.chosen))

theorem inside (i : Fin (d b).n) : arm u (v b) i.val ∈ Zone.arms (N u.2) k := by
  by_cases h : last u.2 = 0
  · obtain ⟨t,e⟩ := w.birth
    rw [arm,ite_eq_left ⟨w.chosen.symm,h⟩,copy,e]
    exact Zone.duplicate (i.isLt.trans_le w.width)
  rw [arm,ite_eq_right (fun a => h a.2)]
  exact w.held h i

theorem quiet_arm (i : Fin (d l).n) : Zone.Quiet (N u.2) (arm u (v l) i.val) := by
  by_cases h : l = b
  · subst l; exact Zone.quiet (w.inside i)
  rw [w.for_others h]
  exact w.quiet l i

end Spec
end NR15.Flag.Aux.Wharf
