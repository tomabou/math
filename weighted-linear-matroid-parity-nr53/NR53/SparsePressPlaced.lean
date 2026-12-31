import NR53.SparsePressDirectory
import NR53.PageSpotTape

/-! After restricting the axes, translate each axis address before looking up a single candidate. -/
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

open Pages.Compressed Phys.Reader.Collect.Balance

open Contacts.Remap

def Reserved (X : Shrink F) : Prop :=
  ∀ i < X.width, X.label i < X.2.2.2.1.1 ∧ X.pos (X.label i) = i

theorem reserved (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    Reserved (copy (sent (sheet r p z v l u x))).1 := by
  obtain ⟨m,τ,C,s,h,g,_,_⟩ := a₀.shared
  let y := sheet r p z v l u x
  have j : Locates (sent y).1 ((layout τ).restrict e.sub) (injectName τ e.sub) :=
    locates (y:=((press y).1,(press y).2,0)) h.filed g.names c e.sub
  obtain ⟨f,a,_⟩ := j.inside (press y).1.1.2.1
  intro i b
  let t : Fin ((sent y).1.width (press y).1.1.2.1) := ⟨i,b⟩
  let X := (copy (sent y)).1
  have l : X.label i = (f t).val := a.label t
  change X.label i < z.1.1.1.1.1 ∧ X.pos (X.label i) = i
  rw [l,h.filed.length]
  exact ⟨(f t).isLt,a.pos t⟩

theorem tracks (g : PressOK Y₀) :
    Pages.Compressed.Tracks (copy (sent Y₀)).1.2.2 (clips Y₀) (exceptions Y₀) := by
  obtain ⟨_,_,a,_⟩ := g
  exact correct_spots a

end NR53.Branched.Restart
