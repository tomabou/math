import NR15.Tier.RbArea
import NR15.Tier.RaTop
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


abbrev Census := Mem (Bool × ℕ)
abbrev Schedule := Census × Mem ℕ
def places (κ : Replace.Packet F) (k : ℕ) := (κ.2.1.2 k).2.2.2.2
def point (κ : Replace.Packet F) (k : ℕ) := (κ.2.1.2 k).1
def mentioned (n : ℕ) (κ : Replace.Packet F) (m : Mem Bool) (k : ℕ) :=
  decide (0 < (enumerate (fun i => m i && places κ k i) n).1)
def census (n : ℕ) (κ : Replace.Packet F) (m : Mem Bool) : Census :=
  tab (false,0) κ.1 fun k => (mentioned n κ m k,level n κ k)
def contender (κ : Replace.Packet F) (f : Census) (k l : ℕ) :=
  decide (k ≤ l) && decide ((f k).2 = (f l).2) && places κ l (point κ k)

def heads (κ : Replace.Packet F) (f : Census) : Mem ℕ :=
  tab 0 κ.1 fun k => last k (contender κ f k) κ.1

def plan (n : ℕ) (κ : Replace.Packet F) (m : Mem Bool) : Schedule :=
  let f := census n κ m
  (f,heads κ f)

variable {y : Schedule}
structure Labels (n : ℕ) (κ : Replace.Packet F) (μ : Fin n → Prop) (y : Schedule) : Prop where
  chosen : ∀ k < κ.1, (y.1 k).1 = true ↔ Reel.flagged κ μ k
  band : ∀ k < κ.1, (y.1 k).2 = level n κ k
  le : ∀ k < κ.1, k ≤ y.2 k
  lt : ∀ k < κ.1, y.2 k < κ.1
  same : ∀ k < κ.1, level n κ k = level n κ (y.2 k)
  includeZone : ∀ k < κ.1, Old.area n κ k ⊆ Old.area n κ (y.2 k)
  max : ∀ k l, k ≤ l → l < κ.1 → level n κ k = level n κ l →
    Old.area n κ k ⊆ Old.area n κ l → l ≤ y.2 k

theorem Engine.mentioned_eq (h : Engine n d N H Q κ μ m) (k : ℕ) :
    mentioned n κ m k = true ↔ Reel.flagged κ μ k := by
  rw [mentioned,decide_eq_true_eq]
  have f := enumerate_spec (fun i => m i && places κ k i) n
  constructor
  · intro w
    obtain ⟨a,g⟩ := f.valid 0 w
    obtain ⟨u,w⟩ := Bool.and_eq_true _ _ |>.mp g
    exact ⟨⟨_,a⟩,w,(h.bits _).mp u⟩
  rintro ⟨i,b,a⟩
  have c : m i.val && places κ k i.val := Bool.and_eq_true _ _ |>.mpr ⟨(h.bits _).mpr a,b⟩
  obtain ⟨j,l,_⟩ := f.all _ i.isLt c
  exact Nat.zero_lt_of_lt l

end NR15.Spur

