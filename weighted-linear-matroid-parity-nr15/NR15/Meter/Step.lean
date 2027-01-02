import NR15.Meter.State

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
variable {x : Source F n} {Y E : Set (Fin n)} {J : ℕ}

namespace Source.State
variable (w : x.State u) (q : Bank.Release r u u₁ g k)
    (c₀ : r.side = x.color)
include w q c₀

theorem pass :
    ∃ N, Roots x.root u₁.owner x.color u₁.price u₁.pile u₁.matrix N ∧
      Uncut.change u₁.matrix N = x.table := by
  obtain ⟨M,h,l⟩ := w.forest
  rw [q.first,q.money,← c₀] at h
  obtain ⟨v,_,y⟩ := q.divided.refine h
  rw [q.next,q.cost,← c₀,q.grid]
  exact ⟨_,v,y.trans l⟩

variable (m : x.scale.2.2 < Mouth.mass x.scale (Bank.area r))
include m

theorem cost (i : Fin n) : x.load u i = x.load u₁ i + r.hours i := by
  obtain ⟨_,v,_⟩ := pass w q c₀
  have k : mark x.scale (Bank.area r) = 1 := ite_eq_left m
  unfold Source.load
  rw [Old.value_eq q w.type (aligned v),k,mul_one]

theorem move : x.State u₁ := by
  refine ⟨pass w q c₀,?_,?_,w.apart q,?_⟩
  · have l := w.prices
    rw [q.first,q.money] at l
    rw [q.next,q.cost,q.divided.origin,l]
  · have h := w.paid
    rw [q.first] at h
    rw [q.next]
    exact h.advance q.divided
  intro i
  have l := w.room i
  rw [cost w q c₀ m] at l
  rw [q.signals.next]
  split
  next v =>
    have e : 0 < r.hours i := v
    omega
  omega

end Source.State

structure Step (x : Source F n) (u u₁ : Bank.Old F n) (g : Bank.Page)
    (i : Fin n) : Prop where
  state : x.State u
  hot : Slope.Hot x.scale x.hit u i
  slot : Chain.Layer x.color g (u.slots i) u u₁ (Slope.cell u i) (u.pile (u.owner i)).1

end NR15.Meter
