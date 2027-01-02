import NR53.WideLabReleaseStamp
import NR53.LapwingRestoreResult
import NR53.InitLabPeriodInPort

/-! Unchanged gate colors and the recovered orientation permit the corrected answer to be issued directly. -/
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

open Rescan.Period
variable {w₀ : Reentry F}
  {τ₀ : Reprice.Task (Ordinary.Name p (Substitute.Pool.chosen r l.2)) w₀.width}
  {ρ₀ : Fin w₀.width → Fin w₀.width}
  {χ₀ : Fin w₀.width → Bool} {s₀ π₀ : Fin w₀.width → ℤ}
  {C₀ : Matrix (Fin w₀.width) (Fin w₀.width) F} {X : Upper (Fin w₀.width)}

theorem permission (u : Released A w L K J V l w₀ (renewToll τ₀ J w) π₀ s₀ C₀)
    (v : InPort w₀.source τ₀ w₀.addr ρ₀ w₀.hidden w₀.ranges X)
    (e : ∀ i ∉ X.hidden, χ₀ i = rowBits w₀.width w₀.source.rows i) :
    Stamp A w L J (Substitute.Pool.chosen r l.2) l τ₀ w₀.addr C₀ s₀ π₀ χ₀ := by
  refine ⟨v.keys,v.entries,u.mask,u.fees,u.twin,u.basis,?_,?_,u.orientation⟩
  · intro j
    rw [e _ (fun t => unit_out τ₀ j (v.realm ▸ X.hidden_subset t))]
    exact decide_eq_true (u.light j)
  obtain ⟨b,q⟩ := u.uniform
  exact ⟨b,fun i => (e _ (fun t => gate_out τ₀ i (v.realm ▸ X.hidden_subset t))).trans (q i)⟩

end NR53.Wedge.Spin.Deferred.Ledger.Restore
