import NR53.WideLabReleaseAxis
import NR53.WideLabPostGuide
import NR53.SparsePressJoint
import NR53.StackRunRanges

/-! A single physical request for the entire released package and its slot directory. -/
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
variable {U : Copy F} {D : Table} {addr : Mem ℕ}
  {z₀ : Request F} {f₀ : Ordinary.Name p S × Bool ↪ Fin n}
  {ι : Type*} {δ : ℝ} {cost : ι → ℝ}

abbrev Input (F : Type) := Restart.Labels × Flip.Board F × Script × Grid F

def input (z : Request F) (σ : Script) (u₀ : Grid F) : Input F :=
  (z.1,z.2.1.1,σ,u₀)

namespace Input

def file (i : Input F) : Request F :=
  (i.1,(i.2.1,i.2.2.1.prices),i.2.2.1.unpack i.2.2.2)
def tag (i : Input F) : Labeled F :=
  (copy i.file,i.2.2.1.cuts,i.2.2.1.addresses i.2.2.2)

def result (i : Input F) : Package F × Fast.Ranges :=
  (packRuns i.tag.1 i.tag.2.1,Fast.spans i.tag.1.1 i.tag.2.1 i.tag.2.2)

structure Ready (i : Input F) : Prop where
  correct : Correct i.2.2.1.1
  width : 0 < i.2.2.1.cuts.1 → 0 < i.2.2.1.width
  sound : Runs.Short.Sound i.tag.1.1 i.tag.2.1 i.tag.2.2

end Input

structure Granted (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J V : Selection p)
    (S : Selection r) (l : Ordinary.Answer) (i : Input F) (cap age : ℕ) : Prop where
  ready : i.Ready
  finalFile : Finalized A w L J V S l i.result.1 cap age
  oriented : Restart.Oriented J i.result.1.2.1 i.result.1.1.table
  width : i.result.1.1.width ≤ i.2.2.1.width
  count : i.result.1.1.count = i.2.2.1.count
  good : Fast.Good i.result.1.1 i.result.2

end NR53.Wedge.Spin.Deferred.Ledger.Restore
