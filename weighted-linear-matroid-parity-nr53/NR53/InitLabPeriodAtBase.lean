import NR53.InitLabPeriodRedo
import NR53.InitLabPeriodTaggedTree
import NR53.InitLabPeriodTrim

/-! Track the leaf name through every pop and carry the virtual flag and length at that name. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix
variable {mask : Mem Bool} {ρ len : Mem ℕ}
open scoped Classical
open Phys.Reader
variable {p s π : Fin n → ℤ} {L K : Set (Fin n)} {γ : Fin n → Bool}
  {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u w : Fin n → Pile F} {c : Fin n}
  {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {v : Fin n → Fin n → F}

namespace Bound

structure AtBase (mask : Mem Bool) (ρ len : Mem ℕ) (u : Fin n → Pile F) (j : Fin n)
    (L : Set (Fin n)) : Prop where
  pin : ∀ i ∈ L, ρ i.val = savedName (u i) j.val 0
  shared : ∀ i ∈ L, mask i.val = mask (ρ i.val)
  length : ∀ i ∈ L, mask i.val = true → len i.val = len (ρ i.val)
  positive : ∀ i ∈ L, mask i.val = true → 0 < len i.val

namespace AtBase
variable (q : AtBase mask ρ len u j L)
include q

theorem down (p : B.Points u L) (v : B.cell c ⊆ L) :
    AtBase mask ρ len B.old c (B.cell c) :=
  ⟨fun _ h => (q.pin _ (v h)).trans (bottom_before p (v h) h),
    fun _ h => q.shared _ (v h),fun _ h => q.length _ (v h),fun _ h => q.positive _ (v h)⟩

theorem branch (r : ∀ i ∈ L, 0 < (u i).2.1) :
    AtBase mask ρ len (Bands.lower u) c (childAt u L c) := by
  refine ⟨?_,fun _ h => q.shared _ h.1,fun _ h => q.length _ h.1,
    fun _ h => q.positive _ h.1⟩
  rintro i ⟨h,y⟩
  rw [q.pin _ h,savedName,ite_eq_right (r _ h).ne,savedName]
  split
  next g =>
    change 0 = (u i).2.1 - 1 at g
    simpa only [Pile.top,Pile.datum,← g] using y
  rfl

theorem base (m : i ∈ L) (v : (u i).2.1 = 0) : ρ i.val = j.val := by
  rw [q.pin _ m,savedName,ite_eq_left v.symm]

theorem same (m : i ∈ L) (v : (u i).2.1 = 0) : mask i.val = mask j.val := by
  rw [q.shared _ m,q.base m v]

theorem real (m : i ∈ L) (v : (u i).2.1 = 0) (y : mask j.val ≠ true) :
    adjusted n mask ρ len u i = u i := by
  rw [adjusted,anchor,q.same m v,ite_eq_right y]

theorem ghost (m : i ∈ L) (v : (u i).2.1 = 0) (y : mask j.val = true) :
    adjusted n mask ρ len u i = virtualPile F i.val j.val (len j.val) := by
  have h := (q.same m v).trans y
  rw [adjusted,anchor,ite_eq_left h,q.length _ m h,q.base m v,v,seedPath_zero]

end AtBase

def reposition (B : Plate F n) (mask : Mem Bool) (ρ len : Mem ℕ) :=
  { B with old := adjusted n mask ρ len B.old }

theorem shifted_points (e : B.Points u L) :
    (reposition B mask ρ len).Points (adjusted n mask ρ len u) L := by
  have z (i) (h : i ∈ L) := (anchor_step mask ρ len i.val (e.exists_at _ h)).2
  refine ⟨fun i h => by rw [adjusted,anchor_size];exact (e.exists_at _ h).trans_le (Nat.le_add_right _ _),?_,?_,?_,?_⟩
  · exact fun i h => (anchor_same i.val (e.from_old _ h)).trans (z i h).2
  · intro i h
    rw [adjusted,(z i h).1]
    exact e.head _ h
  · intro i h
    rw [adjusted,(z i h).1]
    exact e.coeff _ h
  intro i h k a
  rw [adjusted,(z i h).1]
  exact e.entry _ h _ a

end Bound

end NR53.Branched.Rescan.Period
