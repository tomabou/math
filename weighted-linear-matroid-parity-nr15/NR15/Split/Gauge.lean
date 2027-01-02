import NR15.Split.Polar
import NR15.Root.MdCover
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Phys
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Wedge.Spin.Deferred.Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open NR15.Root NR15.Root.Mid NR15.Root.Pivot NR15.Root.Cargo
open NR53.Wedge.Spin.Deferred.Nested.Cut
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Matrix Module Skew
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n p k r i m j j₀ : ℕ} [NeZero n]
  {h : Pitch} {g f u : Part F n} {w : Fin p → ℤ}
  {N H a b M : ℕ} {c : Upper (Fin n)} {U : Finset ℕ}
  {tickets : vertices U → Ticket F n}
  {ρ : Fin n → Fin n} {π : Fin n → ℤ}


open NR15.Root.Solo NR53.Branched.Rescan.Period NR15.Flag.Macro NR15.Flag.Macro.Migrate
variable {I : Type} [Fintype I] [DecidableEq I] {q t : ℕ} {J : Selection p} {S S₀ : Selection r}
  {A : Mat F r p} {L : Prices r q} {task : Reprice.Task (Ordinary.Name p S₀) n}
  {O : Parent F I n k (mates (Branched.layout task))}
  {D : I → Act F n} {book : Binder F} {side : EntryData F}


open NR15.Tenure NR15.Payments NR15.Flag.Lobby
variable {E clocks : Mem ℕ} {deck : Deck F}

open NR53.Wedge.Spin.Crop
variable {α : Layout p S n} {G : Matrix (Fin n) (Fin n) F} {raw : Chart.MixTable F}

variable {m₁ : Chart.Marks F} {B B₁ : Wedge.Form F (Fin n → F)}
  {Y : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {v : Addr} {l₀ : Ordinary.Answer}
  {rel : Fin n → Fin n → Prop} {χ η : Fin n → ℤ} {δ : ℤ}

theorem gauge (u : Capture.Saved A J α (reads B Y) m₁)
    (hist : History rel k c ρ π χ Y η δ)
    (space : c.zone = Set.range α.leg) (b₀ : BasisMove α G)
    (safe : Block (c.zone \ c.hidden) G)
    (line : ∀ i, Line raw G i)
    (eq : physical B₁ = Repair.transport G (physical B))
    (r₀ : Branched.Names α v) (mask : Masks l₀ J S) :
    Capture.Saved A J α (reads B₁ Y) (Chart.adjusted p v l₀.1 (Chart.polar raw) m₁) := by
  refine u.shift hist.axes hist.remote ?_ ?_ eq b₀.unit
    (fun i => polar_row b₀ line _) (fixed_unit space safe) r₀ mask
  · intro i hi
    funext t
    rw [safe.outer (.inl (fun h => h.2 hi))]
    simp [axis,Pi.single_apply,Matrix.one_apply,eq_comm]
  · intro i hi j hj
    rw [safe.outer (.inr (fun h => h.2 hi)),Matrix.one_apply,ite_eq_right]
    rintro rfl
    exact hj hi


end NR15.Stairs
