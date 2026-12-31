import NR53.RapidTicket
import NR53.PressBudget

/-! Direct reader and deletion of two-axis groups, charged at the smaller interval budget. -/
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

def directFee (z : Depot F) (x : Tableau F) :=
  openingFee (tickets z) z.1.1.1.1.1 + Reduce.Peel.area x.1

theorem direct_value (a₀ : Branched.Full A w L J S l (z,x,v) d₀) :
    directFee z x = openingFee (tickets z) z.1.1.1.1.1 +
      Reduce.line z.1.1.1.1.2 * Reduce.line z.1.1.1.1.1 := by
  obtain ⟨n,τ,α,rfl₀,h,_,_,r₀⟩ := a₀.opened
  obtain ⟨C,s,_,b,d⟩ := h.form
  rw [directFee,Reduce.Peel.area,Reduce.Peel.high b,d,b.size,rfl₀]

theorem direct_size (z : Depot F) (x : Tableau F) :
    (normalized z x).2.1 ≤ tickets z :=
  (Reduce.Peel.size_walk _ _ _ _ _).trans (ticket_pack z)

end NR53.Branched.Restart
