import NR15.Tier.HdSegment
import NR15.Tier.HkMeld
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log NR15.Radius
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d : ℕ} [NeZero n] [NeZero m]
  {i j : Fin n} {e : Fin m ↪ Fin n} {u v : Fin m} {w : Fin m → F} {x : Fin n → F}
  {A B : Matrix (Fin n) (Fin n) F} {X Y : Matrix (Fin m) (Fin m) F}
  {z g : Log.Book F} {entry : Log.Entry F} {f : Mem ℕ} {U V : Set (Fin n)}
  {κ κ' : Replace.Packet F} {κ₀ : Replace.Packet F} {μ : Fin n → Prop} {ν : Fin m → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}


structure Orderly (n : ℕ) [NeZero n] (κ : Replace.Packet F) : Prop where
  localAt : ∀ o < κ.1, Forest.Block (Old.area n κ o) (step n κ o)
  monotone : ∀ i j, i < j → j < κ.1 → Old.area n κ i ⊆ Old.area n κ j ∨
    Disjoint (Old.area n κ j) (Old.area n κ i)
  unit : ∀ o < κ.1, IsUnit (step n κ o)

theorem local_step (h : Taped (orderTag n κ).Known r₀ b α π P σ T E)
    (a : b ≤ k) (c : k < b+α.nodes) :
    Forest.Block (Old.area n κ k) (step n κ k) ∧ IsUnit (step n κ k) := by
  induction h with
  | void | pair => simp only [Spin.Structure.nodes] at c; omega
  | @merge o α β _ _ _ _ _ _ _ _ _ _ x y =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at c
    rcases lt_or_ge k (o+α.nodes) with t|t
    · exact x a t
    exact y t c
  | @raise o α _ _ _ _ _ _ j v p _ _ _ held _ _ _ g _ _ d x =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at c
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ c) with t|t
    · subst k
      rw [step,Old.delta,Old.known_pin d,Old.known_area d,d.row]
      exact ⟨block_change _ held (fun i w => Classical.byContradiction
        (fun y => Old.column_active w p (g _ y))),change_unit (Old.column_off p)⟩
    exact x a t
  | adjust _ _ _ x => exact x a c

theorem orderly (h : Taped (orderTag n κ).Known r₀ 0 α π P σ T E) (a : κ.1 = α.nodes) :
    Orderly n κ := by
  have p (k) (t : k < κ.1) := local_step h (Nat.zero_le k) (by rwa [zero_add,← a])
  refine ⟨fun k t => (p k t).1,?_,fun k t => (p k t).2⟩
  intro i j b c
  rcases h.span.nested i j (Nat.zero_le i) b.le (by rwa [zero_add,← a]) with q|q
  · exact Or.inl (fun _ y => q _ y)
  exact Or.inr (Set.disjoint_left.mpr fun {_} x y => q _ y x)

end NR15.Reel
