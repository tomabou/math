import NR53.WideLabUpperLabels
import NR53.SlotRunRoots

/-! Every postorder domain is saturated for the terminal names of the displayed forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}

namespace Bound

def LockedNames (x : Refill.File F) (root : Fin n → Fin n) (o t : ℕ)
    (L : Set (Fin n)) :=
  Restitch.saturated root L ∧ ∀ k, o ≤ k → k < o+t →
    Restitch.saturated root {i : Fin n | Selected x n k i}

theorem linked_merge {t w : ℕ} {J : Set (Fin n)}
    (a : LockedNames x root o t L) (b : LockedNames x root (o+t) w J) :
    LockedNames x root o (t+w) (L ∪ J) := by
  refine ⟨?_,?_⟩
  · rintro i (u|u) j h
    · exact .inl (a.1 i u j h)
    exact .inr (b.1 i u j h)
  intro k u v
  rw [← Nat.add_assoc] at v
  exact (lt_or_ge k (o+t)).elim (a.2 k u) (fun h => b.2 k h v)

theorem linked_raise {t : ℕ} (a : LockedNames x root o t L)
    (b : ∀ i : Fin n, Selected x n (o+t) i ↔ i ∈ L) :
    LockedNames x root o (t+1) L := by
  refine ⟨a.1,?_⟩
  intro k y m
  rw [← Nat.add_assoc] at m
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ m) with r|r
  · subst k
    exact fun i u j e => (b j).mpr (a.1 _ ((b i).mp u) j e)
  exact a.2 k y r

theorem linked_real (u : Spin.Kept (tag x n).Known a o α π p s P B)
    (w : α.Pairs (localName root)) :
    LockedNames x root o α.nodes α.zone := by
  induction u with
  | void => exact ⟨fun _ h => h.elim,by simp [Spin.Structure.nodes];intro k l h; omega⟩
  | @pair o i j =>
    refine ⟨?_,by simp [Spin.Structure.nodes];intro k l h; omega⟩
    rintro k (rfl|rfl) u h
    · exact w.2.2 u (h.trans w.1)
    exact w.2.2 u (h.trans w.2.1)
  | merge _ _ _ c d => exact linked_merge (c w.1) (d w.2)
  | raise _ _ _ _ _ _ _ _ _ _ e y => exact linked_raise (y w) e.area
  | adjust _ _ _ y => exact y w

theorem linked_upper (u : Upper.Kept (tag x n).Known a o X ρ π p s P B)
    (w : Refill.Labels root ρ X) :
    LockedNames x root o X.nodes X.zone := by
  induction u with
  | real h => exact linked_real h w
  | cut =>
    exact ⟨fun i h j e => ((w i h).2 j).mpr e,by simp [Upper.nodes];intro k l h; omega⟩
  | merge _ _ _ c d => exact linked_merge (c w.1) (d w.2)
  | raise _ _ _ _ _ _ _ _ _ _ e y => exact linked_raise (y w) e.area
  | adjust _ _ e y => exact y (w.congr (fun i h => (e i h).2.2.2.symm))

end Bound

end NR53.Branched.Rescan.Period
