import NR15.Tier.VvMount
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


theorem award (q : Vote.Extract x₁ y₁ e₁ b) (w : Normal m₁ y₁) (a : k < y₁.count) :
    Wins x₁ n (b+k) := by
  intro j t i f d u
  obtain ⟨z,m⟩ := q.pick k a
  obtain rfl : j = e₁ z := Fin.ext (t.symm.trans m)
  obtain ⟨v,rfl⟩ := q.inside _ a _ f
  have h := q.sync k a.le
  apply (h.high (a:=v) (b₀:=z) (Set.mem_univ _) (Set.mem_univ _)).mpr
  apply w.rated.wins _ a _ ((q.paired _ a).pin z |>.mp m) _ ((q.clip.area _ a _).mpr f)
  · rwa [← h.price v (Set.mem_univ _),← h.price z (Set.mem_univ _)]
  have r := (Nat.add_lt_add_left a b).trans_le q.endAt
  have u₁ : (orderTag n x₁.tape).col (b+k) (e₁ v) = x₁.vectors (b+k) (e₁ v).val :=
    rectangle_in x₁.vectors r (e₁ v).isLt
  have u₂ : (orderTag m₁ y₁.tape).col k v = y₁.vectors k v.val :=
    rectangle_in y₁.vectors a v.isLt
  rwa [← u₂,q.clip.row _ a,u₁]

theorem segment_order (q : Vote.Extract x₁ y₁ e₁ b) (w : Normal m₁ y₁)
    (a : k < l) (v : l < y₁.count)
    (g : Top n x₁.tape o (b+k)) (h : Top n x₁.tape o (b+l))
    (t : Cedar.Legal n x₁.tape) :
    ∃ i ∈ Old.area n x₁.tape (b+k), ∀ j ∈ Old.area n x₁.tape (b+l), j < i := by
  have c := a.trans v
  have r := (Nat.add_lt_add_left c b).trans_le q.endAt
  obtain ⟨i,x,_⟩ := t.named _ r
  rw [q.region k c] at x
  obtain ⟨i,x,rfl⟩ := x
  have d (s) (u : k < s) (y : s ≤ l) : i ∉ Old.area m₁ y₁.tape s := by
    intro z
    apply Set.disjoint_left.mp (g.end_at (b+s) (by omega)
      (by have := h.bound;omega)) ((q.clip.area k c i).mp x)
    exact (q.clip.area s (y.trans_lt v) i).mp z
  rcases w.sorted k l (Nat.zero_le _) a v with p|⟨s,t,u,p,_,j,m,z⟩
  · exact (d l a le_rfl (p x)).elim
  rcases t.eq_or_lt with rfl|e
  · rw [q.region _ c,q.region _ v]
    refine ⟨e₁ j,⟨j,m,rfl⟩,?_⟩
    rintro _ ⟨i,p,rfl⟩
    exact q.mono (z i p)
  exact (d _ e u.le (p x)).elim

theorem wide_chunk (q : Vote.Extract x₁ y₁ e₁ b) (w : Normal m₁ y₁) (a : k < y₁.count) :
    ¬ Tiny (Old.area n x₁.tape (b+k)) := by
  rw [q.region k a]
  rintro ⟨i,j,h⟩
  have hi : i ∈ e₁ '' Old.area m₁ y₁.tape k := by rw [h];simp
  have hj : j ∈ e₁ '' Old.area m₁ y₁.tape k := by rw [h];simp
  obtain ⟨i,_,rfl⟩ := hi
  obtain ⟨j,_,rfl⟩ := hj
  apply w.wide _ a
  refine ⟨i,j,?_⟩
  change Old.area m₁ y₁.tape k = _
  apply Set.image_injective.mpr e₁.injective
  rw [h,Set.image_insert_eq,Set.image_singleton]

end Prefixes
end NR53.Repair.Actual.Middle.Veil
