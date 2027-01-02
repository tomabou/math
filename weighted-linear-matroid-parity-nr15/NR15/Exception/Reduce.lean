import NR15.Root.MdMeasure
import NR15.Exception.Profile
import NR15.Root.MdTagTime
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


open Wedge.Spin.Deferred.Nested.Cut

def activeMask (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (s : Mem Bool) :=
  tags (scaleAt n κ s D (NR15.Root.Slice.sort 1 0 0))

def packed (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (s : Mem Bool) :=
  compressed n κ D p (activeMask n κ D s)

variable {s₁ : Mem Bool} {w : Mem ℕ}
  (z : NR15.Exception.Ready n d N H b Q κ D p₀ μ s₁ m w)
include z

theorem chosen_flag : heavy n κ s₁ (NR15.Root.Slice.sort 1 0 0) = Reel.flagged κ μ := by
  ext k
  rw [heavy,big,Reel.flagged]
  constructor
  · rintro ⟨_,j,a,h⟩
    exact ⟨j,a,(z.marked j).mp h⟩
  rintro ⟨j,a,u⟩
  have e := (z.marked j).mpr u
  refine ⟨?_,j,a,e⟩
  rw [mass_eq]
  simp only [Nat.mul_zero,mul_one,add_zero,NR15.Root.Slice.sort]
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨j,mem_univ _,by rw [ite_eq_left ⟨e,a⟩]; omega⟩

theorem trace :
    Partition D (Reel.flagged κ μ) (intervals κ.1 D (activeMask n κ D s₁)) := by
  rw [← chosen_flag z]
  exact (z.raw.picked_high).partition

theorem refine_charged :
    Shoal.charged κ μ =
      Spur.series (Reel.step n (packed n κ D p₀ s₁)) (packed n κ D p₀ s₁).1 := by
  rw [Shoal.charged,Reel.marked]
  simp only [zero_add]
  exact (trace z).compressed z.raw


end NR15.Exception
