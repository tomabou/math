import NR15.Current.Step

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

open NR53 NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Mouth NR15.Descent NR15.Ridge
open NR15.Root.High.Logbook Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d b k t n₀ r₀ H D : ℕ}
  {i : Fin n} {j : Fin m} {e : Fin m ↪ Fin n}
  {f g u : Replace.Packet F} {p q : Scale} {X : Finset (Fin n)}
  {A : Set (Fin n)} {B : Set (Fin m)} {x y : Cabinet F}


open NR53.Phys.Bands
structure Slide (p q : Scale) (e : Fin m ↪ Fin n) (f g : Replace.Packet F) : Prop where
  len : g.1 = f.1
  area : ∀ k < f.1, Old.area n f k = e '' Old.area m g k
  time : ∀ k < f.1, (g.2.1.2 k).2.2.2.1 = (f.2.1.2 k).2.2.2.1
  cross : ∀ k < f.1, Cross p q (Old.area n f k) (Old.area m g k)

variable {ψ : Set (Fin m) → ℕ} {φ : Set (Fin n) → ℕ}

theorem Slide.money (v : Slide p q e f g) (r : ∀ {B : Set (Fin m)} {A : Set (Fin n)},
    Cross p q A B → ψ B ≤ φ A) (j : Fin m) :
    massAt ψ g j ≤ massAt φ f (e j) := by
  rw [massAt,massAt,v.len]
  apply sum_le_sum
  intro k h
  have l := mem_range.mp h
  have b : e j ∈ Old.area n f k ↔ j ∈ Old.area m g k := by
    rw [v.area _ l]
    exact ⟨fun ⟨i,g,h⟩ => e.injective h ▸ g,fun h => ⟨j,h,rfl⟩⟩
  rw [v.time _ l,if_congr b rfl rfl]
  split
  · exact Nat.mul_le_mul_left _ (r (v.cross _ l))
  exact le_rfl


end NR15.Current
