import NR53.PeelTraverse
import NR53.LevelCells
import NR53.SlotRunAxes

/-! No positive branch of the cabinet is carried entirely by one pair. Entries below the last positive branch, at depth equal to the pile height, are exempt. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Wedge Spin Spin.Fold Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m d o k i j p r : ℕ} {x : Refill.File F} {y : Cabinet F}
namespace Bound

def Broad (n : ℕ) (y : Cabinet F) :=
  ∀ d (j : Fin n), j ∈ Bands.Level.cell y d j → d < Bands.Level.depth y j.val →
    ¬ Tiny (Bands.Level.cell y d j)

namespace Broad

theorem tiny_subset {L A : Set (Fin n)} (u : Tiny L) (l : A ⊆ L) (z : A.Nonempty) :
    Tiny A := by
  obtain ⟨i,j,rfl⟩ := u
  obtain ⟨k,v⟩ := z
  by_cases a : i ∈ A
  · by_cases b : j ∈ A
    · exact ⟨i,j,Set.Subset.antisymm l (Set.insert_subset_iff.mpr ⟨a,Set.singleton_subset_iff.mpr b⟩)⟩
    refine ⟨i,i,Set.ext ?_⟩
    intro p
    have h := @l p
    simp at h ⊢
    grind
  refine ⟨j,j,Set.ext ?_⟩
  intro p
  have h := @l p
  have t := l v
  simp at h t ⊢
  grind

def pinAt (x : Refill.File F) (o d i : ℕ) :=
  if d = 0 then Fast.headAt x o i else (Fast.read x i o (Fast.depth x i o - d)).2.1

theorem skip (h : Fast.touches x o i ≠ true) :
    pinAt x (o+1) d i = pinAt x o d i := by
  have e : x.cell i (o+1) = x.cell i o := by
    change x.write i o (x.cell i o) = _
    unfold Fast.touches at h
    rw [File.write,ite_eq_right h]
  simp only [pinAt,Fast.headAt,Fast.depth,Fast.state,Fast.read,e]

theorem add (h : Fast.touches x o i = true) (p : d < Fast.depth x i o) :
    pinAt x (o+1) (d+1) i = pinAt x o d i := by
  rw [pinAt,ite_eq_right (Nat.succ_ne_zero _),Fast.depth_add h,Nat.add_sub_add_right]
  cases d with
  | zero =>
    rw [Nat.sub_zero,Fast.read_at (Nat.lt_succ_self o) h]
    rfl
  | succ d =>
    rw [Fast.read_step (by omega : Fast.depth x i o ≠ Fast.depth x i o - (d+1))]
    rfl

end Broad
end Bound

end NR53.Branched.Rescan.Period
