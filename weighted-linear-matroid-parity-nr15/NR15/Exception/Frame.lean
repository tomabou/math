import NR15.Exception.Source

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {Z J : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "Γ" => orderTag n κ

open NR53.Skew NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Hull NR15.Root.Slice NR15.Flag.RT
variable {χ : Fin n → Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {L : Layers} {η : Replace.Packet F} {P : Fin n → ℤ} {v x y : ℕ}
local notation "tip" => Old.pin n κ
local notation "zone" => Old.area n κ
local notation "lo₀" => start L
local notation "hi₀" => stop L
local notation "φ" => compact n κ L p₀
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "loc" => address n L p₀
local notation "Δ" => Old.delta n (compact n κ L p₀)


def owners (g : Fin n → Fin n) (a : ℕ) (i : Fin n) :=
  univ.filter (fun j => g j = i ∧ j.val < a)

def quantity (Z : Finset (Fin n)) (g : Fin n → Fin n) (i : Fin n) :=
  (Z.filter (fun j => g j = i)).card

def portion (κ : Replace.Packet F) (g : Fin n → Fin n) (i : Fin n) :=
  (range κ.1).filter (fun k => g (Old.pin n κ k) = i)

structure Frame (n d N H b Q : ℕ) [NeZero n] (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p : Mem ℕ) (μ : Fin n → Prop)
    (Z : Finset (Fin n)) (g : Fin n → Fin n) (P : Fin n → ℤ)
    (L : Layers) (bad : Finset ℕ) : Prop where
  raw : Raw n (rowBits n d) κ D p
  window : Window n κ (localAt (orderTag n κ) P)
  cells : Cells n d N H b Q κ D μ Z g
  part : Partition D (Reel.flagged κ μ) L
  size : ∀ i, (bad.filter (fun j => g (Old.pin n κ j) = i)).card ≤ 2000 * quantity Z g i ^ 3
  count : ∀ i ∈ Z, ∀ J ⊆ Z, i ∈ J → ∀ v : ℤ,
    (((range κ.1 \ bad).filter fun j => Z.filter ((orderTag n κ).zone j) = J ∧
      v ∈ NR15.Flag.RT.levels (orderTag n κ) i j).card ≤ 4)

namespace Frame
variable (y₀ : Frame n d N H b Q κ D p₀ μ Z g P L bad)
include y₀

theorem some_marks (e : Reel.flagged κ μ k) : (marks κ Z k).Nonempty := by
  obtain ⟨j,j₀,a⟩ := e
  exact ⟨j, mem_filter.mpr ⟨y₀.cells.marked _ a,j₀⟩⟩

theorem few_marks (e : k < κ.1) (a : i ∈ zone k) :
    (marks κ Z k).card ≤ quantity Z g (g i) := by
  apply card_le_card
  intro j j₀
  obtain ⟨u,v⟩ := mem_filter.mp j₀
  exact mem_filter.mpr ⟨u,(y₀.cells.equal _ e _ v).trans (y₀.cells.equal _ e _ a).symm⟩

end Frame


end NR15.Exception
