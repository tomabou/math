import NR15.Root.MdProbe
import NR15.Root.MdLibrary
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Needles
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}
theorem fix_color (u : signs χ i = signs χ j) : χ i = χ j := by
  unfold signs at u
  cases a : χ i <;> cases b : χ j <;> simp [a,b] at *

theorem cellwise (v : Upper.Kept (orderTag n κ).Known r₀ o γ ρ π P σ T E)
    (ri : Ripe γ) (color : ∀ i ∈ γ.zone, signs χ i = σ i)
    (a : o ≤ k) (b : k < o+γ.nodes) :
    ProperAt n χ κ k ∧ 0 < (κ.2.1.2 k).2.2.2.1 := by
  induction v with
  | real =>
    rw [Upper.nodes] at b
    rw [Ripe] at ri
    omega
  | cut => rw [Upper.nodes] at b;omega
  | @merge o γ η _ _ _ _ _ _ _ _ _ _ _ g h =>
    rw [Upper.nodes,← Nat.add_assoc] at b
    rw [Ripe] at ri
    rcases lt_or_ge k (o+γ.nodes) with x|x
    · exact g ri.1 (fun i w => color _ (.inl w)) a x
    exact h ri.2 (fun i w => color _ (.inr w)) x b
  | @raise o γ ρ π P σ T E l j f u A _ pos held allow _ _ _ gap _ _ d g =>
    rw [Upper.nodes,← Nat.add_assoc] at b
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with x|x
    · subst k
      have inner (i : Fin n) (w : offset j f i ≠ 0) : i ∈ γ.zone :=
        Classical.byContradiction (fun y => Old.column_active w u (gap i y))
      have u₀ : (κ.2.1.2 (o+γ.nodes)).2.2.2.1 = l := d.time
      refine ⟨⟨?_,?_,?_,?_,?_⟩,u₀.symm ▸ pos⟩
      · rw [Old.known_pin d]; exact d.pin
      · rwa [Old.known_pin d,Old.known_area d]
      · rw [Old.delta,Old.known_pin d,d.row]
        exact Old.column_off u
      · rw [Old.delta,Old.known_pin d,d.row,Old.known_area d]
        exact inner
      rw [Old.delta,Old.known_pin d,d.row]
      intro i w
      apply fix_color
      rw [color i (inner i w),color j held]
      exact (allow i (Old.column_active w u)).2.symm
    exact g ri color a x
  | adjust _ _ t g =>
    exact g ri (fun i w => (color i w).trans (t i w).2.2.1.symm) a b

theorem straight (v : Upper.Kept (orderTag n κ).Known r₀ 0 γ ρ π P (signs χ) T E)
    (ri : Ripe γ) (u : κ.1 = γ.nodes) :
    Match.Straight n χ κ ∧ (∀ k < κ.1, 0 < (κ.2.1.2 k).2.2.2.1) := by
  have h := fun k (b : k < κ.1) =>
    cellwise v ri (fun i _ => rfl) (Nat.zero_le k) (by rwa [zero_add,← u])
  refine ⟨⟨⟨?_,?_,?_⟩,fun k b => (h k b).1.addr,fun k b => (h k b).1.pivot,
    fun k b => (h k b).1.diag,fun k b => (h k b).1.inside,
    fun k b => (h k b).1.color⟩,fun k b => (h k b).2⟩
  · intro k b
    exact NR15.Log.block_change _ (h k b).1.pivot (h k b).1.inside
  · intro i j x y
    rcases v.taped.span.nested i j (Nat.zero_le i) x.le (by rwa [zero_add,← u]) with q|q
    · exact Or.inl (fun _ y => q _ y)
    exact Or.inr (Set.disjoint_left.mpr fun {_} x y => q _ y x)
  intro k b
  exact change_unit (h k b).1.diag

theorem prepared (v : Upper.Kept (orderTag n κ).Known r₀ 0 γ ρ π P (signs χ) T E)
    (ri : Ripe γ) (u : κ.1 = γ.nodes) (s : Splice.Sound n (κ,D,p₀)) : Bound n χ κ D p₀ :=
  let h := straight v ri u
  ⟨⟨h.1,s⟩,h.2⟩

end NR15.Root.Needles
