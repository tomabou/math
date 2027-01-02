import NR15.Flag.RefitHeight
import NR15.Tier.TrJournal
import NR15.Root.MdStature
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Refit
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset NR15.Run NR15.Flag.Glass NR15.Root NR15.Reel NR15.Filtered
open NR53.Branched NR53.Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {κ : Replace.Packet F} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
    {n i j k b t l N H M : ℕ} {d : Fin n → ℕ} {μ : Fin n → Prop}
    {χ : Fin n → Bool} {m r : Mem Bool} {q : Mem ℕ}
    {ι : Type*} {T U : ι → ℝ} {δ : ℝ}


open NR53.Contacts.Remap

variable {a₀ : ι → Replace.Packet F} {D₀ : ι → Postorder.Split.Table} {p₁ : ι → Mem ℕ}
    {n₀ N₀ H₀ M₀ : ι → ℕ} {r₀ m₀ : ι → Mem Bool} {q₀ : ι → Mem ℕ}
    {e : Bool} {V : Grid F} {K : Matrix (Fin n) (Fin n) F}

open NR15.Spur

open NR53.Wedge.Spin.Fold NR53.Branched.Rescan.Period
variable {φ : Fin n → Fin n}  {Q R : ℕ} {Q₀ R₀ : ι → ℕ}

open NR15.Root.Slice NR15.Root.Weave NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Prefixes NR15.Watch
variable {κ' : Replace.Packet F} {T₁ : ℕ} {z : Front.Cabinet F}


open NR53.Phys
variable {rows : ℕ}

theorem Cover.rise [NeZero n] (w : Cover κ' (limit z T₁) μ M)
    (v : Charted n κ χ z)
    (u : Held n κ κ' (limit z T₁))
    (x : Depth n κ (Weave.marked N H b χ κ) t) :
    Depth n κ' (Weave.marked N H b χ κ') (t+M*M) :=
  deep v u (fun _ => Nat.sub_le ..) w.shallow x

theorem stature [NeZero n] (h : 0 < N)
    (x : Depth n κ (Weave.marked N H b (rowBits n rows) κ) t) :
    Stature n (rowBits n rows) (b+1) t κ := by
  rw [← Retie.lit_bits] at x ⊢
  exact Needles.tall (Weave.unmarked_depth x) h

end NR15.Flag.Refit
