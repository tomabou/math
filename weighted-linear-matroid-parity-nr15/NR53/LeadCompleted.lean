import NR53.LeadCell
import NR53.RestitchSetup
import NR53.RestartLimit

/-! Every physical reconstruction satisfying the established restart invariants has the local reuse property at every index. -/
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

open Packing
variable {y : Package F}

theorem Supports.rules (a : Supports A w L J S l τ y α q P₀ A₀ H)
    (priority : Restitch.Priority y.1 n) :
    ∀ j < y.1.count, Restitch.FollowsAt y.1 n j := by
  intro j h
  apply Restitch.all_rules (a.setup priority) a.order
    (Supports.names a.listed a.pairs) (fun _ _ => rfl) (fun _ _ => rfl)
    (by intro _ u;omega) j (Nat.zero_le j)
  rw [zero_add,← a.count]
  exact h

theorem Rebuilt.rules (b : Rebuilt A w L J S l y)
    (priority : Restitch.Priority y.1 y.1.width) :
    ∀ j < y.1.count, Restitch.FollowsAt y.1 y.1.width j := by
  obtain ⟨_,_,_,_,_,_,_,k⟩ := b
  rw [k.size] at priority ⊢
  exact k.rules priority

end NR53.Branched.Restart
