import NR15.Roll.Sheet
import NR15.Root.MdCarried
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell

open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


open NR15.Root.Carve
variable {q₁ : ℕ} {q₀ : ι → ℕ}


def across (n N H a b M q₁ : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ : Mem Bool) (V : Grid F) :=
  let t := tags (scaleAt n κ b₀ D (sort N H b))
  let d := overOnly κ.1 (tags (scaleAt n κ b₀ D (sort N H a))) t
  let s := Perch.stroke n q₁ H M (compressed n κ D p₀ t) true V
  Perch.stroke n q₁ H M (compressed n κ D p₀ d) true s

theorem Permit.across_ok (y : Permit n N H a b M κ D p₀ b₀)
    (c : q₁ ≤ n) (r : q₁ ≤ H*H) (v : Handoff.Table n q₁ K V₁) :
    Handoff.Table n q₁ (restAt n κ b₀ N H a * K) (across n N H a b M q₁ κ D p₀ b₀ V₁) := by
  have z := (boundaries (N:=N) (H:=H) (a:=a) (b:=b) (b₀:=b₀) y.raw).partition
  have hy := y.toLayout.all_large
  have p := Perch.stroke_ok (e:=true) (Perch.no_sort hy.stage) c r v
  have g := Perch.stroke_ok (e:=true) (Perch.no_sort y.stage) c r p
  have m := restore_eq (N:=N) (H:=H) (a:=a) (b₀:=b₀) y.raw
  rw [(over_divides (y₀:=sort N H b) (b₀:=b₀)).split y.raw le_rfl,y.middle.split y.raw le_rfl,
    Matrix.mul_assoc] at m
  have t : IsUnit (passing n κ b₀ N H a) := y.raw.charge _
  have w := t.mul_right_inj.mp m.symm
  rw [w,Matrix.mul_assoc,z.compressed y.raw,hy.chosen.partition.compressed y.raw]
  exact g


end NR15.Root.Shell
