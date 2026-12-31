import NR53.RestitchSync
import NR53.RestartLimit

/-! The same real coordinates occur before and after projection. Muting dummy axes cannot modify the tracked fee on any of them. -/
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

theorem Placed.priority (z : Placed τ a e x v c) (u : Aligned a α)
    (b : Restitch.Played (orderTag n x.2.2) α.zone (leafFees n x.2.1)) :
    Restitch.Priority (clean (arrange x v c)).1 (clean (arrange x v c)).1.width := by
  have r : (arrange x v c).1.width = m := z.assigned.size
  rw [show (clean (arrange x v c)).1.width = m from r]
  apply b.transfer (e:=e) z.assigned.slots (z.maps.includes u)
  intro i h
  have y : i ∈ realm τ := by
    rw [← z.maps.real]
    rw [u.zone] at h
    exact h
  have p₀ := fees_read (x:=(arrange x v c).1) z.mark r
  change leafFees m (cleanFile (arrange x v c).1 c).table i = _
  rw [p₀,maskFee,ite_eq_right (real_active τ y)]
  change leafFees m x.table i = _
  rw [z.assigned.fees];rfl

end NR53.Branched.Restart
