import NR53.LeadCompleted
import NR53.LeadPass
import NR53.RestitchProject

/-! Trace the new pivot rule back to the old coordinates through the projection and cleaning maps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Shrink F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

variable {side₀ : Fin n → Bool} {γ : Spin.Structure (Fin m)}
  {y : Package F} {M : Form F (Fin m → F)} {A₂ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {P₂ : FamilyOut F (Fin m)} {c : Mem F} {root : Mem ℕ}
open Spin.Crop

variable {z : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
variable {D : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {Z W : List (Fin n)}
  {b : Bool}

set_option maxHeartbeats 900000 in
theorem Placed.traced (z : Placed τ a e x v c) (u : Aligned a α)
    (b' : Rebuilt A w L J S l (clean (arrange x v c)))
    (d : Postorder.Prepared D g₀ b α π q s P₀ A₀ H Z W)
    (pack : orderTag n x.2.2 = D.next g₀)
    (pr : Restitch.Priority (clean (arrange x v c)).1 (clean (arrange x v c)).1.width)
    (side : ∀ i ∈ α.zone, shades n x.2.1 i = Restitch.sideAt Z s i) :
    Restitch.Traced (D.session g₀) s Z (clean (arrange x v c)).1 e α.zone := by
  apply Restitch.traced d _ (z.maps.includes u) _ _
  · rw [← pack]
    exact z.assigned.slots
  · intro i h
    exact (congrFun (ztones (x:=x) z.assigned) i).symm.trans (side _ h)
  · have r := b'.rules pr
    rw [show (clean (arrange x v c)).1.width = m from z.assigned.size] at r
    exact r

end NR53.Branched.Restart
