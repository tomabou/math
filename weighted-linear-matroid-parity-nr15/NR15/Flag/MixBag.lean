import NR15.Flag.Mix
import NR15.Flag.FlatPaid
/-! Removing duplicate addresses without a bound on their maximum,
since epoch serial numbers persist. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Mix
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ} {c : Bool}
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

open NR15.Root.DNS
variable {A B D : Ids} {x : ι → Ids}


abbrev Bin := Ids × Mem Bool
def empty : Bin := ((0,fun _ => 0),fun _ => false)
def insertAt (x : Bin) (i : ℕ) : Bin :=
  if x.2 i then x else (pushId i x.1,store x.2 i true)
def scanIds (x : Bin) (A : Ids) (n : ℕ) :=
  NR53.scan x (fun i s => insertAt s (A.2 i)) n
def collect (x : Bin) (A : Ids) := scanIds x A A.1
def unique (A : Ids) := (collect empty A).1
def simple (A : Ids) := Set.InjOn A.2 (range A.1)
def good (x : Bin) := simple x.1 ∧ ∀ i, x.2 i = true ↔ i ∈ Tile.names x.1

variable {r₀ : Bin}
theorem push (i : ℕ) : Tile.names (pushId i A) = insert i (Tile.names A) := by
  unfold Tile.names pushId
  simp only [range_add_one,image_insert,store_same]
  congr 1
  apply image_congr
  exact fun j h => store_other _ _ (mem_range.mp h).ne

theorem push_simple (v : simple A) (h : i ∉ Tile.names A) : simple (pushId i A) := by
  intro j u k b e
  change store A.2 A.1 i j = store A.2 A.1 i k at e
  rw [Finset.mem_coe,mem_range] at u b
  change j < A.1+1 at u
  change k < A.1+1 at b
  rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|z
  · rw [store_same] at e
    by_contra w
    rw [store_other _ _ (Ne.symm w)] at e
    exact h (mem_image.mpr ⟨k,mem_range.mpr (by omega),e.symm⟩)
  rw [store_other _ _ z.ne] at e
  rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|w
  · rw [store_same] at e
    exact (h (mem_image.mpr ⟨_,mem_range.mpr z,e⟩)).elim
  rw [store_other _ _ w.ne] at e
  exact v (mem_range.mpr z) (mem_range.mpr w) e

theorem empty_good : good empty := by simp [good,empty,simple,Tile.names]

theorem good.next (v : good r₀) (i : ℕ) : good (insertAt r₀ i) := by
  unfold Mix.insertAt
  split
  · exact v
  next h =>
    refine ⟨push_simple v.1 (mt (v.2 _).mpr h),?_⟩
    intro j
    change store r₀.2 i true j = true ↔ j ∈ Tile.names (pushId i r₀.1)
    rw [push,mem_insert]
    by_cases e : j = i
    · subst j;simp
    rw [store_other _ _ e,or_iff_right e,v.2]

theorem good.insert_names (v : good r₀) (i : ℕ) :
    Tile.names (insertAt r₀ i).1 = insert i (Tile.names r₀.1) := by
  unfold Mix.insertAt
  split
  next h => exact (insert_eq_of_mem ((v.2 _).mp h)).symm
  exact push _

theorem good.scan (v : good r₀) (A : Ids) (n : ℕ) :
    good (scanIds r₀ A n) ∧
    Tile.names (scanIds r₀ A n).1 = Tile.names r₀.1 ∪ (range n).image A.2 := by
  induction n with
  | zero => exact ⟨v,by simp [scanIds,NR53.scan]⟩
  | succ n ih =>
    refine ⟨ih.1.next _,?_⟩
    change Tile.names (insertAt (scanIds r₀ A n) (A.2 n)).1 = _
    rw [ih.1.insert_names,ih.2,range_add_one,image_insert,union_insert]

theorem collect_names (v : good r₀) :
    Tile.names (collect r₀ A).1 = Tile.names r₀.1 ∪ Tile.names A := (v.scan A A.1).2

theorem unique_names (A : Ids) : Tile.names (unique A) = Tile.names A := by
  rw [unique,collect_names empty_good]
  simp [empty,Tile.names]

theorem unique_simple (A : Ids) : simple (unique A) := (empty_good.scan A A.1).1.1

theorem simple.card (p : simple A) : #(Tile.names A) = A.1 := by
  rw [Tile.names,card_image_of_injOn p,card_range]

theorem unique_le (A : Ids) : (unique A).1 ≤ A.1 := by
  rw [← (unique_simple A).card,unique_names]
  exact card_image_le.trans_eq (card_range _)

end NR15.Flag.Aux.Mix
