import NR15.Tier.NaSpread
import NR15.Tier.JdGate
import NR15.Height.Ready
import NR15.Height.Total
import NR15.Compact.Use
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


structure Widths (n d N H : ℕ) (κ : Replace.Packet F) : Prop where
  positive : 0 < H
  rows : d ≤ n
  rank : d ≤ H*H
  tall : κ.1 ≤ H*H
  cols : n ≤ N
  count : κ.1 ≤ N

structure Given (n d N H Q : ℕ) [NeZero n] (κ : Replace.Packet F)
    (μ : Fin n → Prop) (m : Mem Bool) : Prop extends Widths n d N H κ where
  bits : ∀ i : Fin n, m i.val = true ↔ μ i
  depth : ∀ i : Fin n,
    #((range κ.1).filter fun k => Reel.flagged κ μ k ∧ i ∈ Old.area n κ k) ≤ H
  witness : ∃ α π p s T B Z,
    Kept (orderTag n κ).Known true 0 α π p s T B ∧ κ.1 = α.nodes ∧
    (∀ i ∈ α.zone, s i = Branched.signs (rowBits n d) i) ∧
    (∀ i : Fin n, μ i → i ∈ Z) ∧ Limited (orderTag n κ) α Z (Q:ℤ)

structure Proper (n d : ℕ) [NeZero n] (κ : Replace.Packet F) (k : ℕ) : Prop where
  addr : (κ.2.1.2 k).1 = (Old.pin n κ k).val
  pivot : Old.pin n κ k ∈ Old.area n κ k
  diag : Old.delta n κ k (Old.pin n κ k) = 0
  inside : ∀ i, Old.delta n κ k i ≠ 0 → i ∈ Old.area n κ k
  color : ∀ i, Old.delta n κ k i ≠ 0 → (i.val < d ↔ (Old.pin n κ k).val < d)

theorem from_taped (h : Taped (Γ).Known r₀ b α π P σ T E)
    (a₀ : b ≤ k) (v₀ : k < b+α.nodes)
    (s : ∀ i ∈ α.zone, σ i = Branched.signs (rowBits n d) i) :
    Proper n d κ k := by
  induction h with
  | void | pair => simp only [Spin.Structure.nodes] at v₀; omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ x y =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at v₀
    rcases lt_or_ge k (o+α.nodes) with t|t
    · exact x a₀ t (fun i h => s i (Or.inl h))
    exact y t v₀ (fun i h => s i (Or.inr h))
  | @raise o α _ _ _ _ _ _ j v p _ _ _ held allow _ _ g _ _ y x =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at v₀
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ v₀) with t|t
    · subst k
      have l : ∀ i, Old.delta n κ (o+α.nodes) i ≠ 0 → i ∈ α.zone := by
        rw [Old.delta,Old.known_pin y,y.row]
        exact fun i a => Classical.byContradiction fun b => Old.column_active a p (g i b)
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [Old.known_pin y];exact y.pin
      · rw [Old.known_pin y,Old.known_area y];exact held
      · rw [Old.delta,Old.known_pin y,y.row];exact Old.column_off p
      · rw [Old.known_area y];exact l
      intro i a
      have j₁ := l _ a
      rw [Old.delta,Old.known_pin y,y.row] at a
      have f := (allow.coeff _ a).2
      rw [s _ j₁,s _ held] at f
      rw [Old.known_pin y]
      simp only [Branched.signs,Branched.rowBits,decide_eq_true_eq] at f
      split at f <;> split at f <;> omega
    exact x a₀ t s
  | adjust _ _ y x => exact x a₀ v₀ fun i h => (y i h).2.2.trans (s _ h)

end NR15.Spur

