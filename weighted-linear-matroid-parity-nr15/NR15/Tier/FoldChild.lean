import NR15.Tier.FoldHeavy
/-! At the bottom of a stamp interval, gather every immediate child,
including those that do not have a directory entry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def under (w : Book F) (q i : ℕ) :=
  inFoot w q i && decide (lastAt w.2 q + 1 ≤ Level.depth w.1 i)
def below (w : Book F) (q i : ℕ) :=
  Level.label w.1 i (lastAt w.2 q + 1)
def withinChild (w : Book F) (q j i : ℕ) :=
  under w q i && decide (below w q i = j)
def childHub (w : Book F) (q j : ℕ) := withinChild w q j j

theorem child_at (p : Level.Sound n x) (q : Slot x) (i j : Fin n) :
    withinChild (book x) q.val j.val i.val = true ↔ i ∈ Cell p q j := by
  simp only [withinChild,under,Bool.and_eq_true,decide_eq_true_eq,
    foot_iff (p:=p),Cell,mem_filter,and_assoc]
  rw [below,show (book x).1 = Uncut.thin x from rfl,thin_label,thin_depth]
  rfl

theorem child_here (m : i ∈ Cell p q j) : j ∈ Cell p q j := by
  obtain ⟨a,b⟩ := mem_filter.mp m
  have h := ((Level.layers p.own p.order _).tree j ⟨i,b⟩).here
  exact mem_filter.mpr ⟨in_core.mpr (within p (in_core.mp a) b (by omega) h),h⟩

theorem child_test (p : Level.Sound n x) (q : Slot x) (j : Fin n) :
    childHub (book x) q.val j.val = true ↔ j ∈ Children p q := by
  rw [childHub,child_at p,Children,mem_filter,and_iff_right (mem_univ _)]
  exact ⟨fun h => ⟨j,h⟩,fun ⟨_,h⟩ => child_here h⟩

def underRows (w : Book F) (q i : ℕ) :=
  under w q i && decide (i < Level.count w.1)
def intoCell (w : Book F) (q : ℕ) (f : ℕ → Bool) (i : ℕ) (a : Mem Ids) :=
  let j := below w q i
  if f i then store a j (pushId i (a j)) else a
def collect (w : Book F) (q : ℕ) (f : ℕ → Bool) :=
  NR53.scan (fun _ => (0,fun _ => 0)) (intoCell w q f)

theorem collect_eq (w : Book F) (q : ℕ) (f : ℕ → Bool) (m j : ℕ) :
    collect w q f m j = NR53.enumerate (fun i => f i && decide (below w q i = j)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let b := fun i => f i && decide (below w q i = j)
    change intoCell w q f m (collect w q f m) j =
      if b m then pushId m (NR53.enumerate b m) else NR53.enumerate b m
    rw [show NR53.enumerate b m = _ from ih.symm]
    by_cases t : f m = true
    · by_cases h : below w q m = j
      · simp [intoCell,b,t,h]
      simp only [intoCell,t,ite_true,store_other _ _ (Ne.symm h),b,h,decide_false,
        Bool.and_false,Bool.false_eq_true,ite_false]
    simp [intoCell,b,t]

def listsAt (w : Book F) (q : ℕ) :=
  collect w q (under w q) (Level.width w.1)
def rowsAt (w : Book F) (q : ℕ) :=
  collect w q (underRows w q) (Level.width w.1)

theorem listsAt_names (p : Level.Sound n x) (q : Slot x) (j : Fin n) :
    Names (listsAt (book x) q.val j.val) (Cell p q j) := by
  rw [listsAt,collect_eq,show Level.width (book x).1 = Level.width x from rfl]
  exact listed p (fun i => child_at p q i j)

theorem rowsAt_names (p : Level.Sound n x) (q : Slot x) (j : Fin n) :
    Names (rowsAt (book x) q.val j.val) (black x (Cell p q j)) := by
  rw [rowsAt,collect_eq,show Level.width (book x).1 = Level.width x from rfl]
  apply listed p
  intro i
  rw [black,mem_filter,← child_at p,underRows,withinChild,
    show Level.count (book x).1 = Level.count x from rfl]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  tauto

end NR15.Tier.Fold
