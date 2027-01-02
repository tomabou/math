import NR15.Tier.VtMount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}

open Spin.Fold
variable {xs ys ws : List (Slip F (Fin n))} {a₀ b₀ : Slip F (Fin n)} {η : Replace.Packet F}

open Actual.Gauge Spin.Deferred.Nested
variable {ρ ψ : Fin n → Fin n} {R₀ : Reduce.Peel.State F} {fees : Mem ℤ} {m : Menu n}
  {J K G : Matrix (Fin n) (Fin n) F} {A : (Fin n → F) →ₗ[F] (Fin n → F)}

open NR15.Filtered NR15.Cedar Branched.Rescan
variable {x : Tableau F}

open NR15.Small.Screen.Dual.Forecast.Sprint Wedge.Spin.Crop
variable {m₁ : ℕ} [NeZero m₁] {e₁ : Fin m₁ ↪ Fin n} {x₁ y₁ : Refill.File F}
  {L : Set (Fin n)} {c : ℕ}


structure Tiled (n : ℕ) (x : Refill.File F) (c : ℕ) (L : Set (Fin n)) : Prop where
  touched : ∀ k < c, Old.area n x.tape k ⊆ L
  piece : ∀ k < c, ∃ m, ∃ (_ : NeZero m), ∃ (e : Fin m ↪ Fin n) (y : Refill.File F) (b : ℕ),
    Vote.Extract x y e b ∧ Normal m y ∧ k < b+y.count ∧ b ≤ k ∧ Set.range e ⊆ L ∧
      ∀ l < c, ∀ i ∈ Set.range e, i ∈ Old.area n x.tape l → l < b+y.count

theorem Tiled.blank (n : ℕ) (x : Refill.File F) (L : Set (Fin n)) : Tiled n x 0 L :=
  ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Tiled.grow (a : Tiled n x₁ b L) (p : Disjoint L (Set.range e₁))
    (q : Vote.Extract x₁ y₁ e₁ b) (w : Normal m₁ y₁) :
    Tiled n x₁ (b+y₁.count) (L ∪ Set.range e₁) := by
  have r (k) (l : b ≤ k) (u : k < b+y₁.count) :
      Old.area n x₁.tape k ⊆ Set.range e₁ := by
    rw [← Nat.add_sub_of_le l]
    exact fun i h => q.inside _ (by omega) i h
  refine ⟨?_,?_⟩
  · intro k h
    rcases lt_or_ge k b with d|d
    · exact (a.touched k d).trans Set.subset_union_left
    exact (r _ d h).trans Set.subset_union_right
  intro k h
  rcases lt_or_ge k b with d|d
  · obtain ⟨m,t,e,y,b',f,u,g,j,s,l⟩ := a.piece k d
    refine ⟨m,t,e,y,b',f,u,g,j,s.trans Set.subset_union_left,?_⟩
    intro o z i x v
    rcases lt_or_ge o b with e|e
    · exact l o e i x v
    exact (Set.disjoint_left.mp p (s x) (r o e z v)).elim
  exact ⟨m₁,inferInstance,e₁,y₁,b,q,w,h,d,Set.subset_union_right,
    fun _ h _ _ _ => h⟩

theorem Tiled.extract (a : Tiled n x₁ b L) (p : Disjoint L (Set.range e₁))
    (q : Back.Inserted e₁ (orderTag n x₁.tape) (orderTag m₁ y₁.tape) b)
    (w : Normal m₁ y₁) (g : StrictMono e₁)
    (fees : ∀ i, x₁.table.2 (e₁ i).val = y₁.table.2 i.val) :
    Vote.Extract x₁ y₁ e₁ b := by
  have t (k : ℕ) (u : k < y₁.count) :
      (x₁.flags (b+k)).1 = (e₁ (Old.pin m₁ y₁.tape k)).val :=
    q.pin k u _ (w.rated.names k u)
  refine ⟨⟨fun _ h i => (q.area _ h i).symm,fun _ h => (q.time _ h).symm,
    fun _ h => (q.base _ h).symm,?_,?_⟩,?_,q.internal,q.size,fees,g,
    fun _ h => ⟨_,t _ h⟩⟩
  · intro k u j e
    have r : (x₁.flags (b+k)).1 = (e₁ j).val := e
    rw [e₁.injective (Fin.ext (r.symm.trans (t _ u)))]
    exact w.rated.names _ u
  · intro k u i
    rw [q.row k u,Back.on_image]
  exact fun k u i h => Set.disjoint_left.mp p (a.touched _ u h) (Set.mem_range_self i)

end Prefixes
end NR53.Repair.Actual.Middle.Veil
