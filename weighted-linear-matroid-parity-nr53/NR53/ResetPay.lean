import NR53.ResetValid

/-! Carry the exact partition produced by the update computation through the relabeling stage of the restart. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff

section
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
variable {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
open Phase
variable {y : ArchiveOut F}
variable {m₀ : Bool} {t : Replace.Packet F}
open Postorder
variable {D Y : Postorder.Job F} {g₀ : Fin n ≃ Fin D.width} {u₀ : Fin n ≃ Fin Y.width}
  {Z W : List (Fin n)} {cut len : ℕ → ℕ} {lag : Grid ℤ}
open Postorder.Split
variable {ι : Type*} {δ : ℝ} {Y₀ : Sheet F}
open Contacts.Remap
variable {S₀ : Table} {σ : ℝ}

theorem PressOK.clipped (g : PressOK Y₀) :
    Divided (copy (sent Y₀)).1 (clips Y₀) ∧ (clips Y₀).1 ≤ 6*Y₀.1.1.1.1.1.2+2 := by
  obtain ⟨_,U,h,w,k⟩ := g
  refine ⟨Runs.from_update h,?_⟩
  have r := h.result.2
  rw [w] at r
  exact r.trans (by omega)

abbrev TaggedIn (F : Type) := Request F × Table

def along (y : Sheet F) : TaggedIn F := (sent y,clips y)

end

/-! Charge extraction, sampling, contact writes, and the removal of dormant entries in one program. -/
section
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {σ : ℝ}
open Postorder.Split Contacts.Remap
variable {δ : ℝ} {x : Shrink F} {t : TaggedIn F} {s₀ : Table}

def rejoin (v : TaggedIn F) := refolded (copy v.1) v.2

end

end NR53.Branched.Restart
