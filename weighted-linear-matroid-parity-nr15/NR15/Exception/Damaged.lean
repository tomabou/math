import NR15.Exception.Frame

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
include y₀

theorem count_gaps (i : Fin n) :
    ((gaps L bad).filter (fun j => g (ax j) = i)).card ≤ 2000 * quantity Z g i ^ 3 := by
  classical
  let R := (gaps L bad).filter (fun j => g (ax j) = i)
  have e (k : ℕ) : ∃ j, k ∈ R → j ∈ bad ∧ lo₀ k ≤ j ∧ j ≤ hi₀ k := by
    by_cases b : k ∈ R
    · obtain ⟨t,m,u,w⟩ := (mem_filter.mp (mem_filter.mp b).1).2
      exact ⟨t,fun _ => ⟨m,u,w⟩⟩
    exact ⟨0,fun h => (b h).elim⟩
  choose f hf using e
  have s (k) (a : k ∈ R) : k < L.1 := mem_range.mp (mem_filter.mp (mem_filter.mp a).1).1
  apply le_trans _ (y₀.size i)
  apply card_le_card_of_injOn f
  · intro k a
    obtain ⟨m,r,u⟩ := hf k a
    refine mem_filter.mpr ⟨m,?_⟩
    rw [(y₀.part.intervals y₀.raw (s k a) r u le_rfl).1,← Hull.pivot (p₀:=p₀) (s k a)]
    exact (mem_filter.mp a).2
  intro k a l b₀ h
  have j (t) (m : t ∈ R) := y₀.part.found y₀.raw (s t m) (hf t m).2.1 (hf t m).2.2
  rw [← j k a,← j l b₀,h]

theorem compact_marks (q : k < L.1) :
    0 < quantity Z g (g (ax k)) := by
  rw [Hull.pivot q]
  have w := y₀.part.bound y₀.raw q
  exact (card_pos.mpr (y₀.some_marks (y₀.part.last q).2.2)).trans_le
    (y₀.few_marks w (y₀.raw.proper w).pivot)

theorem compact_equal (q : k < L.1) (a : Δ k i ≠ 0) :
    g i = g (ax k) := by
  have e := (y₀.part.proper y₀.raw q).inside i a
  rw [Hull.mask q] at e
  rw [Hull.pivot q]
  exact y₀.cells.equal _ (y₀.part.bound y₀.raw q) _ e

end Frame


end NR15.Exception
