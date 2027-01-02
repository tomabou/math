import NR15.Exception.Frame
import NR15.Exception.Between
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


namespace Frame
variable (y₀ : Frame n d N H b Q κ D p₀ μ Z g P L bad)
  {C : Finset ℕ}
include y₀

theorem four (i : Fin n) (hc : ∀ k ∈ C, Origin n κ μ L p₀ bad i k)
    (hv : ∀ k ∈ C, (visits n (φ) i k).card = v)
    (hx : ∀ k ∈ C, (marks κ Z (loc k i.val)).card = x) : C.card ≤ 4 := by
  rcases C.eq_empty_or_nonempty with d₀|⟨t,t₀⟩
  · simp [d₀]
  let J := marks κ Z (loc t i.val)
  have o := hc t t₀
  obtain ⟨j,e⟩ := y₀.some_marks o.hit
  have e₀ := (mem_filter.mp e).2
  apply le_trans _ (y₀.count j (mem_filter.mp e).1 J (filter_subset ..) e
    (reading κ P i j (loc t i.val)))
  apply card_le_card_of_injOn (fun k => loc k i.val)
  · intro k w
    have a := hc k w
    have eq₁ := Origin.equal_marks y₀.raw a o ((hx k w).trans (hx t t₀).symm)
    have m : j ∈ marks κ Z (loc k i.val) := eq₁.symm ▸ e
    have eq₂ := Origin.clock_equal y₀.raw y₀.part a o P (mem_filter.mp m).2 e₀
      ((hv k w).trans (hv t t₀).symm)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr a.time,a.good⟩,
      eq₁,eq₂ ▸ at_level y₀.raw a.time y₀.window a.active j⟩
  intro k e l f r
  exact Origin.inject y₀.raw y₀.part (hc k e) (hc l f) r

end Frame


end NR15.Exception
