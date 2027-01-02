import NR15.Exception.Terms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Crew

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M v x y h : ℕ} [NeZero n]
  {i j : Fin n} {A B K : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {Y V X : Grid F}
  {m : Mem Bool} {w : Mem ℕ} {R D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {Z : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "tip" => Old.pin n κ

local notation "ars" => axisId a w v
local notation "ts" => timesId a κ w v
local notation "src" => point κ
local notation "val₀" => group κ w

variable {n₀ d₀ N₀ H₀ Q₀ b₀ a₀ l₀ k₀ t₀ v₀ : ι → ℕ}
  {f : ι → Replace.Packet F} {m₀ : ι → Mem Bool} {w₀ : ι → Mem ℕ}
  {X₀ Y₀ : ι → Grid F} {R₀ D₀ : ι → Directory}
  {Z₀ : Type} {z₀ : ι → Z₀}


def leaders (κ : Replace.Packet F) (w : Mem ℕ) : Finset ℕ :=
  (range κ.1).filter (fun t => first κ w t)

theorem earlier (a : k ∈ leaders κ w) (y : t < k) : val₀ t ≠ val₀ k :=
  fun z => (lead κ w k).mp (mem_filter.mp a).2 ⟨t,y,z⟩

theorem unique (a : k ∈ leaders κ w) (b : t ∈ leaders κ w) (e : val₀ k = val₀ t) : k = t := by
  rcases lt_trichotomy k t with h|h|h
  · exact (earlier b h e).elim
  · exact h
  exact (earlier a h e.symm).elim

theorem once (p : Profile n d N H b Q κ m w Z g) :
    ∑ t ∈ leaders κ w, paidMarks n κ m w t ≤ Z.card := by
  let key := fun t => g (tip t)
  have y (t) (e : t ∈ leaders κ w) : val₀ t = (key t).val :=
    Config.label p (mem_range.mp (mem_filter.mp e).1)
  have h : Set.InjOn key ↑(leaders κ w) := by
    intro t a k b u
    apply unique a b
    rw [y t a,y k b,u]
  calc
    _ = ∑ t ∈ leaders κ w, quantity Z g (key t) := by
      apply sum_congr rfl
      intro t e
      rw [paidMarks,y t e,marked p]
    _ = ∑ j ∈ (leaders κ w).image key, quantity Z g j := (sum_image h).symm
    _ ≤ Z.card := by
      rw [show (∑ j ∈ (leaders κ w).image key, quantity Z g j) = _ from
        sum_card_fiberwise_eq_card_filter Z ((leaders κ w).image key) g]
      exact card_filter_le .. 

theorem effort (p : Profile n d N H b Q κ m w Z g) (δ : ℝ) :
    ∑ t ∈ leaders κ w, Kernel.bill δ N H b (paidMarks n κ m w t) ≤
      Spur.adjust δ H (N*(H*Q)) := by
  have e := Nat.mul_le_mul_left b (once p)
  have h := e.trans p.cost
  unfold Kernel.bill Spur.adjust
  rw [← mul_sum,← Nat.cast_sum,Nat.cast_mul (α:=ℝ) N,mul_assoc _ (b:ℝ),
    ← Nat.cast_mul,mul_assoc]
  gcongr


end NR15.Exception.Crew
