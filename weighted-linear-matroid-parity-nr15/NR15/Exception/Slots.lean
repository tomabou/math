import NR15.Exception.Damaged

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

theorem count_slots (i : Fin n) : (portion (φ) g i).card ≤ 6*b := by
  apply le_trans _ (y₀.cells.hits i)
  apply card_le_card_of_injOn (block L)
  · intro k e
    obtain ⟨e₀,v⟩ := mem_filter.mp e
    have q : k < L.1 := mem_range.mp e₀
    have u := y₀.part.source _ q
    obtain ⟨a,b₀,j⟩ := y₀.part.last q
    refine mem_filter.mpr ⟨mem_range.mpr u,?_,?_⟩
    · rw [Hull.pivot q,y₀.raw.constant u a b₀] at v
      exact v
    obtain ⟨x,r,m⟩ := j
    have f := y₀.raw.blocks.next u
    rw [← f] at b₀
    exact ⟨x, y₀.raw.inclusion u a (Nat.le_of_lt_succ b₀) f.le r,m⟩
  intro k e l f a
  rcases lt_trichotomy k l with t|t|t
  · exact ((y₀.part.strict _ _ t (mem_range.mp (mem_filter.mp f).1)).ne a).elim
  · exact t
  exact ((y₀.part.strict _ _ t (mem_range.mp (mem_filter.mp e).1)).ne a.symm).elim

theorem black_size (w : k < L.1) : (owners g d (g (ax k))).card ≤ b := by
  have q := y₀.part.bound y₀.raw w
  rw [Hull.pivot w]
  exact y₀.cells.black _ q _ (y₀.raw.proper q).pivot

theorem total_size (w : k < L.1) :
    (owners g n (g (ax k))).card * (H*H) ≤ 2*N*b := by
  have q := y₀.part.bound y₀.raw w
  rw [Hull.pivot w]
  refine le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
    (y₀.cells.total _ q _ (y₀.raw.proper q).pivot)
  intro i e
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp e).2.1⟩

end Frame


end NR15.Exception
