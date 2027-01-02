import NR53.ResetPay
import NR53.ResetPriority

/-! The next search receives the full persistent directory and the order invariant. Each call constructs the update intervals once. -/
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
open Contacts.Remap
variable {S₀ : Table} {σ : ℝ}

abbrev Resumed (F : Type) := Surface F × Packing.IndexStack F

def resume (y : Sheet F) : Resumed F := attach y.2.1.1.1 (rejoin (along y))

def Resumable (y : Sheet F) :=
  let a := (rejoin (along y)).1
  PressOK y ∧ y.2.1.1.1 ≤ a.width ∧ a.rows ≤ a.width

def Works (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (K : Selection p)
    (T : Selection r) (u : Ordinary.Answer) (z : Depot F) (b : Resumed F) :=
  Branched.Full A w L K T u b.1 b.2 ∧ anchored b.1.1 ∧
    b.1.1.1.1.1.1.2 ≤ z.1.1.1.1.2 ∧ b.1.1.1.1.1.1.1 ≤ z.1.1.1.1.1

set_option maxHeartbeats 1200000 in
theorem resumes (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (b₀ : anchored z) (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := sheet r p z v l u x
    Resumable y ∧ Works A w L K T u z (resume y) := by
  let y := sheet r p z v l u x
  have q := pressOK a₀ b₀ c e
  have g := after_press_ordered a₀ c e
  have h : Rebuilt A w L K T u (rejoin (along y)) := Rebuilt.refold
    (U:=copy (sent y)) (S₀:=clips y) g.1 q.clipped.1
  have t : Restitch.Priority (rejoin (along y)).1 (rejoin (along y)).1.width :=
    refolded_priority (U:=copy (sent y)) (S₀:=clips y) g.2.2.2
  exact ⟨⟨q,h.legal⟩,h.attach_full t,h.attach_bands t,g.2.1,g.2.2.1⟩

end NR53.Branched.Restart
