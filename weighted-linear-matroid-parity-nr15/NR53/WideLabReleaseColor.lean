import NR53.WideLabReleaseStamp

/-! All ordinary colors outside the suspended region remain unchanged by the release. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore
open Branched Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {a : Layout p S n} {e : Fin m ↪ Fin n} {V : Selection p}
  {i j k : Fin n} {x : Branched.Shrink F}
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
open Ledger.Masks
variable {σ : Script} {u u₀ : Grid F} {grades : ℕ → ℤ}

open Branched.Rescan.Period.Bound
variable {cap age : ℕ} {η : Spin.Structure (Fin m)} {j₀ : Fin m}
  {lit₀ : Fin m → Bool}

open Postorder.Split Contacts.Remap
variable {U : Copy F} {D : Postorder.Split.Table} {addr : Mem ℕ}
  {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
  {ι : Type*} {δ : ℝ} {cost : ι → ℝ}

variable {τ₀ : Reprice.Task (Ordinary.Name p S) n} {board : Flip.Board F}
  {X Y : Upper (Fin n)}
  {V₀ : Type} [Fintype V₀] [DecidableEq V₀] {Γ : V₀ → Spin.Structure (Fin n)}
  {a₀ t₀ : ℤ} {X₀ Y₀ : List (Fin n)} {M₀ : Form F (Fin n → F)} {q' : Fin n → ℤ}

theorem ordinary_color {B : Fin m → ℤ} {e : Fin n ↪ Fin m}
    {lit : Fin n → Bool}
    (g : Restored α X.hidden π (blend e X B (Branched.signs lit)) t a₀ t₀ H A₀ X₀ q D₀)
    (f : Branched.signs side₀ = twist X₀ (blend e X B (Branched.signs lit))) :
    ∀ i ∉ X.hidden, side₀ i = lit i := by
  intro i h
  have a := congrFun f i
  rw [twist,ite_eq_right (fun m => h (g.hidden i m)),blend_ordinary h] at a
  unfold Branched.signs at a
  cases u : side₀ i <;> cases v : lit i <;> simp [u,v] at a ⊢

end NR53.Wedge.Spin.Deferred.Ledger.Restore
