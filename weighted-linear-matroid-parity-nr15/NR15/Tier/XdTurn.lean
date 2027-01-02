import NR15.Tier.XcTurn
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}

open NR15.Reel NR15.Shoal NR15.Log Transit
open Postorder Postorder.Split


theorem tape_size (n d b : ℕ) (z : Cabinet F) (buf : Buffer F) :
    (command n d b z buf).file.tape.2.1.1 = n := rfl

def shiftedTrials (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F)
    (n R : ℕ) (V : Grid F) :=
  let ls := Review.woven (recorded n w) solver w
  Transmit.pass R n (Review.hot_output solver w).2.2 ls.1 ls.2 V

def replanted (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F)
    (n R : ℕ) (x : Pencil F) (μ : Mem Bool) (labels : Mem ℕ) :=
  replant solver w n x.cabinet μ labels R (shiftedTrials solver w n R x.trials)

section 
open NR15.Ruler NR15.Handoff NR15.Transmit

theorem rows_shifted
    (u : Probe (Review.hot_output solver w).2.2
      (Review.woven (recorded n w) solver w) b G D) :
    Rows (Pencil.vectors n x₁) R D (replanted solver w n R x₁ μ labels) := by
  refine ⟨le_rfl,?_⟩
  intro k a
  let Z := x₁.trials
  let ls := Review.woven (recorded n w) solver w
  let op := (Review.hot_output solver w).2.2
  have h := (u.old.undo Z true a).backward_eq u.units.1
  have v : NR15.Transmit.View n (Log.undo R true ls.1 Z k) (NR15.Log.product n ls.1 *ᵥ Pencil.vectors n x₁ k) :=
    fun i _ => congrFun h i
  have s := line_trim (separated (G:=G) (d:=n) (fun i j _ => iff_of_true i.isLt j.isLt)) u.lines a v
  have f := (u.new.act (sway R n op (Log.undo R true ls.1 Z)) true a).forward_eq u.units.2
  rw [Transmit.full _ _ s] at f
  rw [u.action,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  exact f

end
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
