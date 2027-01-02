import NR53.UncutResetValid
import NR53.WindowTrial
import NR53.RapidNormalize
import NR53.ResetProgram

/-! Zeroing the field blocks before the refill scan gives precisely the reduced control data for the next move. Cumulative lengths, fees and coefficients are preserved. -/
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
  {i j k : Fin n} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}
variable {y : Package F} {c : Mem F} {Z : Grid F} {a : ℕ}
open Postorder.Split Contacts.Remap
variable {S₀ : Table} {X : Shrink F} {U : Copy F} {ι : Type*} {σ δ : ℝ}
  {t₁ : TaggedIn F} {z₁ : Sheet F}
variable {v₁ : ι → Package F} {Z₁ : ι → Grid F} {T₁ : ι → ℝ} {v₂ : ι → TaggedIn F}

def reduced (y : Surface F) : Surface F := (Window.control y.1,y.2)

end

/-! Refill the reduced control state and read the unmasked numerical grid at the cost of the compressed exchange. -/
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

theorem resumed_grid (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := sheet r p z v l u x
    Window.Stored (resume y).1.1 (grid y) := by
  let y := sheet r p z v l u x
  have q := pressOK a₀ b₀ c e
  have g := after_press_ordered a₀ c e
  have wk := (resumes a₀ b₀ c e).2
  have b : Rebuilt A w L K T u (rejoin (along y)) := Rebuilt.refold
    (U:=copy (sent y)) (S₀:=clips y) g.1 q.clipped.1
  have d := b.uncut_grid (t₁:=along y) q.clipped.1
  obtain ⟨n,τ,C,s,m,_⟩ := wk.1.shared
  refine ⟨d,wk.2.1,?_⟩
  rw [Window.axes,m.filed.length]
  exact m.filed.trace.depth

end

end NR53.Branched.Restart
