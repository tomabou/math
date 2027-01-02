import NR15.Meter.Pops
import NR53.TieLabMidCutTickets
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

structure Source (F : Type) [Field F] (n : ℕ) where
  root : Fin n → Fin n
  start : Cabinet F
  real : Set (Fin n)
  table : Matrix (Fin n) (Fin n) F
  scale : Mouth.Scale
  cap : ℕ
  hit : Set (Fin n)

namespace Source
def color (x : Source F n) := shade n x.start
def load (x : Source F n) (u : Bank.Old F n) :=
  value (mark x.scale) (system u)

structure State (x : Source F n) (u : Bank.Old F n) : Prop where
  forest : ∃ M, Roots x.root u.owner x.color u.price u.pile u.matrix M ∧
    Uncut.change u.matrix M = x.table
  prices : startPrices u.pile u.owner u.price = leafPrice n x.start
  paid : Books x.start u.owner u.pile
  live : Separate x.real u.owner u.pile
  room : ∀ i, u.slots i + x.load u i ≤ x.cap

variable {x : Source F n}
namespace State
variable (w : x.State u)
include w

theorem type : Aligned (system u) := by
  obtain ⟨_,a,_⟩ := w.forest
  exact Meter.aligned a

theorem depth (i : Fin n) : u.slots i ≤ x.cap :=
  (Nat.le_add_right ..).trans (w.room i)

theorem space (h : Slope.Hot x.scale x.hit u i) : u.slots i < x.cap := by
  apply Nat.lt_of_lt_of_le _ (w.room i)
  apply Nat.lt_add_of_pos_right
  obtain ⟨_,a,_⟩ := w.forest
  have k : 0 < (u.pile i).1 := (a.top_size i).symm ▸ h.live
  have tp : 0 < high (system u) i := Nat.pos_of_ne_zero (mt (a.valid i).head.mpr k.ne')
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr tp,?_⟩
  rw [bill,mark,zero]
  have l : x.scale.2.2 < Mouth.mass x.scale (Slope.bundle (system u).pin i) := h.high
  rw [ite_eq_left l,mul_one]
  exact k

theorem apart (q : Bank.Release r u u₁ g k) : Separate x.real u₁.owner u₁.pile := by
  constructor
  · intro i
    rw [w.live.closed i,w.live.closed (u₁.owner i),q.first,q.next,q.divided.above]
  intro i h
  have e := w.live.flat i h
  by_cases m : i ∈ Bank.area r
  · exact False.elim ((drop_open q.divided i (Nat.ne_of_gt m)).2.2.2.ne' e)
  rw [← (Old.off q m).2,e]

end State
end Source

end NR15.Meter
