import NR53.ResetValid
import NR53.BandsRestart

/-! Changing stored contact values does not change the test for priority among eligible pivots. Both positions and prices are computed from the same flags. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {c : Mem F} {y : Package F} {M : Grid F}
open Postorder.Split Contacts.Remap
variable {S₀ : Table} {X : Shrink F} {U : Copy F} {ι : Type*} {σ δ : ℝ}

open Restitch
variable {R : Mem (Grid F)}

theorem unchanged_favor (i : Fin n) (o : ℕ) :
    favored (withBlocks y R).1 n i o ↔ favored y.1 n i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [favored,favored]
    by_cases e : Selected y.1 n o i
    · rw [ite_eq_left (show Selected (withBlocks y R).1 n o i from e),ite_eq_left e]
      rfl
    rw [ite_eq_right (show ¬Selected (withBlocks y R).1 n o i from e),ite_eq_right e]
    exact ih

theorem unchanged_extent (i : Fin n) (o : ℕ) :
    Restitch.extent (withBlocks y R).1 n i o = Restitch.extent y.1 n i o := by
  induction o with
  | zero => rfl
  | succ o ih =>
    rw [Restitch.extent,Restitch.extent]
    by_cases e : Selected y.1 n o i
    · rw [ite_eq_left (show Selected (withBlocks y R).1 n o i from e),ite_eq_left e]
      rfl
    rw [ite_eq_right (show ¬Selected (withBlocks y R).1 n o i from e),ite_eq_right e]
    exact ih

theorem unchanged_late (i : Fin n) (o : ℕ) :
    LateAt (withBlocks y R).1 n o i ↔ LateAt y.1 n o i := by
  rw [LateAt,LateAt,unchanged_extent]
  rfl

theorem unchanged_price (i : Fin n) (o : ℕ) :
    (withBlocks y R).1.price n o i = y.1.price n o i := by
  have s : (withBlocks y R).1.flags = y.1.flags := rfl
  induction o with
  | zero => rfl
  | succ o ih =>
    unfold Refill.File.price at ih ⊢
    change ((withBlocks y R).1.write i.val o ((withBlocks y R).1.cell i.val o)).2.1 =
      (y.1.write i.val o (y.1.cell i.val o)).2.1
    simp only [Refill.File.write,s]
    split <;> simp only [ih]

theorem keep_priority (p : Priority y.1 n) (R : Mem (Grid F)) :
    Priority (withBlocks y R).1 n := by
  intro o v j e i b h t q l
  rw [unchanged_extent,unchanged_extent] at l
  rw [unchanged_price,unchanged_price] at t
  exact (unchanged_favor _ _).mpr (p o v j e i b ((unchanged_favor _ _).mp h) t q l)

theorem keep_ordering {ρ : ℕ → Fin n → ℕ} (p : Restitch.Ordering y.1 n ρ) (R : Mem (Grid F)) :
    Restitch.Ordering (withBlocks y R).1 n ρ := by
  refine ⟨p.inj,?_,?_,?_⟩
  · intro o v i j h
    rw [unchanged_late,unchanged_late] at h
    exact p.same o v i j h
  · intro o v i j h t
    exact p.later o v i j (mt (unchanged_late _ _).mpr h) ((unchanged_late _ _).mp t)
  intro o v j e i b t q
  rw [unchanged_price,unchanged_price] at t
  rw [unchanged_extent,unchanged_extent,unchanged_favor,unchanged_favor]
  exact p.best o v j e i b t q

theorem refolded_priority
    (p : Priority (clean (package U)).1 (clean (package U)).1.width) :
    Priority (refolded U S₀).1 (refolded U S₀).1.width := by
  rw [refolded_eq]
  exact keep_priority p _

end NR53.Branched.Restart
