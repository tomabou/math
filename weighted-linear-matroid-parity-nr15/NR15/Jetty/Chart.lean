import NR15.Jetty.Pass
import NR15.Tangent.Course
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jetty

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
open NR15.Root.High NR15.Root.High.Logbook NR15.Cedar NR15.Vote NR15.Radius
open Postorder Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {n m k l o j t a r : ℕ}
  {f g : Replace.Packet F} {i x : Fin n} {e : Fin m ↪ Fin n}
  {R : ℕ → ℕ → Prop} {color : Fin n → Bool} {μ : Fin n → Prop}
  {G : Matrix (Fin n) (Fin n) F}
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
set_option maxHeartbeats 700000
open Branched.Refill
variable {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {H H' : Form F (Fin n → F)} {y z : File F} {vs vs' : Fast.Ranges}
  {bit : ℕ → Bool}
local notation "u₀" => Old.replay τ y H
local notation "u₁" => Old.replay τ z H'
local notation "C" => Logbook.count

variable {b c d d' : ℕ} {old fresh : Fin n → ℤ}
  {U V : Set (Fin n)} {toll : Fin n → ℕ}
  {f' g' : Replace.Packet F} {y' : Fin m}
open NR15.Tangent NR15.Wade


structure Chart (e : Fin m ↪ Fin n) (f g : Replace.Packet F) (b : ℕ) : Prop where
  start : Blank f (Set.range e) b
  room : b+g.1 ≤ f.1
  area : ∀ k < g.1, Old.area n f (b+k) = e '' Old.area m g k
  pin : ∀ k < g.1, Spans e (f.2.1.2 (b+k)).1 (g.2.1.2 k).1
  time : ∀ k < g.1, (f.2.1.2 (b+k)).2.2.2.1 = (g.2.1.2 k).2.2.2.1
  row : ∀ k < g.1, ∀ i, (orderTag n f).col (b+k) (e i) = (orderTag m g).col k i

namespace Chart
variable (u : Chart e f g b)
include u

theorem mem (h : k < g.1) : e y' ∈ P (b+k) ↔ y' ∈ Q k := by
  rw [u.area k h]
  exact ⟨fun ⟨_,d,r⟩ => e.injective r ▸ d, fun h => ⟨_,h,rfl⟩⟩

theorem within : Within f (Set.range e) b g.1 := by
  intro k t
  rw [u.area k t]
  exact Set.image_subset_range _ _

theorem rank (i : Fin m) (h : k ≤ g.1) : C f (e i) (b+k) = C g i k := by
  induction k with
  | zero => exact u.start (e i) (Set.mem_range_self i)
  | succ k ih =>
    rw [← Nat.add_assoc]
    by_cases r : i ∈ Q k
    · rw [Logbook.succ ((u.mem h).mpr r), Logbook.succ r,ih (by omega)]
    rw [Logbook.equal (mt (u.mem h).mp r), Logbook.equal r,ih (by omega)]

theorem course (h : k < g.1) : Course e f g (b+k) k := by
  have v : b+k < f.1 := (Nat.add_lt_add_left h _).trans_le u.room
  refine ⟨v,h,u.area k h,fun i _ => u.rank i h.le,u.pin k h,congrArg _ (u.time k h),?_⟩
  intro i _
  have q : f.2.2 (b+k) (e i).val = g.2.2 k i.val :=
    (rectangle_in f.2.2 v (e i).isLt).symm.trans
      ((u.row _ h i).trans (rectangle_in g.2.2 h i.isLt))
  have p : (e i).val = (f.2.1.2 (b+k)).1 ↔ i.val = (g.2.1.2 k).1 := by
    rw [eq_comm,(u.pin k h).fixed,eq_comm]
  simp only [item,q,p]

end Chart


end NR15.Jetty
