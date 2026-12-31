import NR53.CountIndexTable
import NR53.SlotBlockIndex
import NR53.NeedleIndices

/-! Order statistics in a counted block by one descent. The result is its ordinal in the mathematical increasing enumeration. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c d e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}

section
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict)

theorem before_strict (m : a ∈ S) (d : a < b) : before S a < before S b := by
  unfold before
  apply card_lt_card
  refine ⟨fun _ t => mem_filter.mpr ⟨(mem_filter.mp t).1,(mem_filter.mp t).2.trans d⟩,?_⟩
  exact fun h => (lt_irrefl a) (mem_filter.mp (h (mem_filter.mpr ⟨m,d⟩))).2

theorem before_lt (m : a ∈ S) : before S a < #S :=
  card_lt_card ⟨filter_subset ..,fun t => (lt_irrefl a) (mem_filter.mp (t m)).2⟩

theorem before_unique (u : a ∈ S) (w : b ∈ S) (d : before S a = before S b) : a = b := by
  rcases lt_trichotomy a b with t|t|t
  · exact ((before_strict u t).ne d).elim
  · exact t
  exact ((before_strict w t).ne d.symm).elim

theorem before_at (t : ℕ) (l : j < #S) :
    before S (pointAt S t j) = j := by
  have y : S.filter (fun a => a < pointAt S t j) = (range j).image (pointAt S t) := by
    ext a
    simp only [mem_filter,mem_image,mem_range]
    constructor
    · rintro ⟨m,q⟩
      obtain ⟨k,p,rfl⟩ := point_present t m
      refine ⟨k,lt_of_not_ge fun w => ?_,rfl⟩
      rcases w.eq_or_lt with rfl|z
      · exact (lt_irrefl _ q)
      exact q.not_ge (point_strict t z p).le
    rintro ⟨k,p,rfl⟩
    exact ⟨point_mem _ (p.trans l),point_strict t p l⟩
  rw [before,y,card_image_of_injOn,card_range]
  intro a m b u e
  rcases lt_trichotomy a b with k|k|k
  · exact ((point_strict t k ((mem_range.mp u).trans l)).ne e).elim
  · exact k
  exact ((point_strict t k ((mem_range.mp m).trans l)).ne e.symm).elim

end

/-! Selecting the j-th occupied slot by a logarithmic descent, with no scan over gaps. -/
section
open Phys.Uncut.Timeline.Track (pointAt point_mem)

abbrev Node := ℕ × ℕ × ℕ
def down (B : Board) (y : Node) : Node :=
  let r := y.1-1
  let i := 2*y.2.1
  let c := size (B r i)
  if y.2.2 < c then (r,i,y.2.2) else (r,i+1,y.2.2-c)
def walk (B : Board) (h i j : ℕ) := scan (h,i,j) (fun _ => down B)
def selectAt (B : Board) (h i j : ℕ) := (walk B h i j h).2.1
def position (S : Finset ℕ) (a r : ℕ) : Node :=
  (r,idx a r,before (block S r (idx a r)) a)

theorem Counts.down (c : Counts H S B) (m : a ∈ S) (e : r < H) :
    OrderTree.down B (position S a (r+1)) = position S a r := by
  have y : idx a (r+1) = idx a r / 2 := by rw [idx_add];simp [idx]
  have z : before (block S r (idx a r)) a < #(block S r (idx a r)) :=
    before_lt (mem_block.mpr ⟨m,rfl⟩)
  let i := idx a (r+1)
  have d : (idx a r = 2*i ∨ idx a r = 2*i+1) := by unfold i;omega
  simp only [position,OrderTree.down,Nat.add_sub_cancel,c r e.le]
  rcases d with l|l
  · rw [before_left S l]
    rw [l] at z
    rw [ite_eq_left z,l]
  rw [before_right S l,ite_eq_right (not_lt.mpr (Nat.le_add_right ..)),l,Nat.add_sub_cancel_left]

theorem Counts.select (c : Counts H S B) (e : h ≤ H) (m : j < #(block S h i)) :
    selectAt B h i j = pointAt (block S h i) 0 j := by
  let a := pointAt (block S h i) 0 j
  have u : a ∈ block S h i := point_mem 0 m
  obtain ⟨l,t⟩ := mem_block.mp u
  have v : before (block S h i) a = j := before_at _ m
  have p (k : ℕ) (d : k ≤ h) : walk B h i j k = position S a (h-k) := by
    induction k with
    | zero => rw [position,Nat.sub_zero,t,v];rfl
    | succ k ih =>
      rw [show walk B h i j (k+1) = OrderTree.down B (walk B h i j k) from rfl,ih (by omega),
        show h-k=h-(k+1)+1 by omega,c.down l (by omega)]
  rw [selectAt,p h le_rfl,Nat.sub_self,position,idx_zero]

end

end NR53.OrderTree
