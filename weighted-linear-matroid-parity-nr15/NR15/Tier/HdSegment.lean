import NR15.Tier.HdInterval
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


theorem support (h : Kept (orderTag n κ).Known r₀ b α π P σ T E) (z : k < α.nodes) :
    Old.pin n κ (b+k) ∈ α.zone ∧
    Old.delta n κ (b+k) (Old.pin n κ (b+k)) = 0 ∧
    ∀ j, Old.delta n κ (b+k) j ≠ 0 → j ∈ α.zone := by
  obtain ⟨i,r,t,u,w⟩ := h.taped.colors (Nat.le_add_right _ k) (Nat.add_lt_add_left z b)
  have d : Old.pin n κ (b+k) = i := by
    change (κ.2.1.2 (b+k)).1 = i.val at t
    simp [Old.pin,t,i.isLt]
  unfold Old.delta
  rw [d]
  exact ⟨r,Old.column_off u,fun j a => (w j (Old.column_active a u)).1⟩

theorem block_chain {f : ℕ → Matrix (Fin n) (Fin n) F} {p : ℕ → Prop}
    (h : ∀ k < l, Forest.Block U (f k)) : Forest.Block U (chain f p l) := by
  induction l with
  | zero => exact trivial_block
  | succ l ih =>
    have d := ih (fun k w => h k (Nat.lt_succ_of_lt w))
    by_cases b : p l
    · rw [taken b]
      exact d.same (h _ (Nat.lt_succ_self _))
    rw [skipped b];exact d

theorem full_block (h : Kept (orderTag n κ).Known r₀ b α π P σ T E) :
    Forest.Block α.zone (full n κ b α.nodes) := by
  exact block_chain (fun _ z => block_change _ (support h z).1 (support h z).2.2)

theorem full_unit (h : Kept (orderTag n κ).Known r₀ b α π P σ T E) :
    IsUnit (full n κ b α.nodes) := by
  exact Filtered.unit (fun _ z _ => change_unit (support h z).2.1)

theorem segment_empty (h : Kept (orderTag n κ).Known r₀ b α π P σ T E)
    (t : ∀ i ∈ α.zone, ¬ μ i) :
    marked κ μ b α.nodes = 1 := by
  apply Filtered.vacant
  rintro k z ⟨i,u,v⟩
  exact t i (h.taped.span.inside _ (Nat.le_add_right _ k) (Nat.add_lt_add_left z b) i u) v

end NR15.Reel
