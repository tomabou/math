import NR15.Return.Landed
import NR53.SparsePressThinned
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Branched.Restitch NR53.Skew
open NR53.Postorder NR53.Postorder.Split NR53.Wedge.Spin.Crop
variable {f g : Refill.File F} {a : Fin m ↪ Fin n} {i j₀ : Fin m}
  {c : Upper (Fin n)} {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {G K : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ : Replace.Packet F}
  {Z : Set (Fin n)} {z : Shelf F}

open Contacts.Remap

def label (t : Stage F) (u : Data F) : Restart.Labeled F := (copy (order t u),u.1.2.2.2)
def Fit (x : Labeled F) := Runs.Short.Sound x.1.1 x.2.1 x.2.2

variable {S₀ : Selection t.rows} {u : Data F}
variable [NeZero n] {e : Reprice.Task (Ordinary.Name t.pairs S₀) n}
namespace Base
variable (v : Base t X S₀ u n e c r ρ π τ s Q A₀ K)
include v

theorem fit : Fit (label t u) := by
  obtain ⟨m,η,a,p₀,k⟩ := v.place
  obtain ⟨γ,P₂,A₂,M,f,_⟩ := p₀.bridge k v.holds v.archive v.twin
  refine ⟨Supports.admissible (U:=copy (order t u)) f.clean v.divided,?_,v.stored.bound.sound.tracks⟩
  intro i h
  let x := (copy (order t u)).1
  let j : Fin m := ⟨i,lt_of_lt_of_eq h p₀.assigned.size⟩
  have l : x.label i = (a j).val := p₀.assigned.label j
  change x.label i < u.1.2.2.1.old.2.1.1 ∧ x.pos (x.label i) = i
  rw [l,v.stored.bound.sound.width]
  exact ⟨(a j).isLt,p₀.assigned.pos j⟩

end Base

end NR15.Port
