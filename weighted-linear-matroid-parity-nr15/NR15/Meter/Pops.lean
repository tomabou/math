import NR15.Meter.Weight

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Meter

open NR53 NR53.Wedge NR53.Phys NR53.Front NR53.Repair NR53.Repair.Actual.Middle NR15.Ridge
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H k d t : ℕ} {i j : Fin n}
  {a b c : Deck F n} {p : Mouth.Scale} {f : Set (Fin n) → ℕ} {γ : Fin n → Bool}
  {δ : Fin n → ℕ} {z : Cabinet F} {S : Set (Fin n)}
  {u u₀ u₁ : Bank.Old F n} {χ : Fin n → Bool}
  {root : Fin n → Fin n} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {r : Actual.Middle.Layer F n} {g : Bank.Page} {y : Slope.Panel F}

theorem still (f : Set (Fin n) → ℕ) (q : Bump a b δ) (v : Aligned b)
    (x : Still a b i) (h : δ i = 0) (g : (b.pole i).1 = (a.pole i).1) :
    value f b i = value f a i := by
  unfold value
  rw [q.height,h,Nat.add_zero]
  refine sum_congr rfl ?_
  intro d t
  have y := q.region v (mem_range.mp t).le
  rw [h,Nat.add_zero] at y
  rw [bill,bill,y,show b.pole i = a.pole i from Prod.ext g x.2]

namespace Old
variable (q : Bank.Release r u u₁ g k)
include q
open Classical

theorem hit (m : i ∈ Bank.area r) : Raised (system u₁) (system u) i := by
  obtain ⟨_,w,l,h⟩ := drop_open q.divided i (Nat.ne_of_gt m)
  exact ⟨show Pile.Same (u₁.pile i) _ by rw [w]; exact Pile.Same.refl _,
    show _ = (u₁.owner i).val by rw [q.next]; exact l,h⟩

theorem off (m : i ∉ Bank.area r) :
    Still (system u₁) (system u) i ∧ u.pile i = u₁.pile i := by
  obtain ⟨w,l,_⟩ := drop_closed q.divided i (Nat.eq_zero_of_not_pos m)
  refine ⟨⟨show u.owner i = u₁.owner i by rw [q.next,q.first,w],congrArg Prod.snd l.symm⟩,l.symm⟩

theorem bump (v : Aligned (system u₁)) :
    Bump (system u₁) (system u) (Ridge.add (· ∈ Bank.area r)) := by
  refine create _ v ?_ ?_ (fun _ h => hit q h) (fun _ h => (off q h).1)
  · change ∀ i j, u.owner i = u.owner j → _
    rw [q.first]
    exact Bank.area_top r
  intro i
  change u.owner (u₁.owner i) = u.owner i
  rw [q.first,q.next,q.divided.above]

theorem value_eq (w : Aligned (system u)) (v : Aligned (system u₁))
    (f : Set (Fin n) → ℕ) (i : Fin n) :
    value f (system u) i =
      value f (system u₁) i + r.hours i * f (Bank.area r) := by
  have b := bump q v
  by_cases m : i ∈ Bank.area r
  · rw [raised f b w (hit q m) (by simp only [Ridge.add,m,↓reduceIte]),zero]
    have e : Slope.bundle (system u).pin i = Bank.area r := by
      change Slope.bundle u.owner i = _
      rw [q.first]
      ext j
      exact ⟨fun h => (Bank.area_top r j i h).mpr m,fun h => q.one j h i m⟩
    rw [e,(drop_open q.divided i (Nat.ne_of_gt m)).1]
    rfl
  have t := off q m
  rw [still f b w t.1 (by simp only [Ridge.add,m,↓reduceIte]) (congrArg Prod.fst t.2),
    Nat.eq_zero_of_not_pos (show ¬0 < r.hours i from m),zero_mul,Nat.add_zero]

end Old

end NR15.Meter
