import NR15.Tier.FoldSchedule
/-! Reads of the final matrix and each pivot row/column at the
instant just before its operation are batched into one solve. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

open Matrix NR53.Skew NR53.Skew.Hubs NR53.Phys.Drain NR53.Wedge
open NR15.Flag.Ordered (Slice)
namespace Wave
variable {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {h : Fin n → Pile F}
  {A B C : Square F n} {π : Fin n → ℤ}
  {G L : Type} [DecidableEq L] {τ : Reprice.Task G n}
  {f₀ : L → G} {pay : L → ℤ} {T : Set H}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)} {ρ : Fin n → Fin n}

open NR53.PartialMove

def source (w : Book F) (K : Grid F) :=
  rectangle (rows w) (cols w) (fetch (Level.count w.1) K)

def evolution (x : Cabinet F) (K : Grid F) (d : ℕ) (i j : Fin n) :=
  execute (source (book x) K) (schedule x) d i.val j.val

theorem short (e : ink x i) : i.val < rows (book x) :=
  e.trans_le ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem moves {c : Fin n → F} {K : Grid F} (p : Level.Sound n x)
    (u : Uncut.Depicts (Level.count x) C c K) :
    Moves p (shade x C) (evolution x K) := by
  constructor
  · intro i j h _
    rw [evolution,execute,source,rectangle_in _ (short h) (small p j)]
    exact fetch_eq u _ _
  intro q i j _ _
  rw [evolution,execute,move_eq p]
  rfl

def sample (v : Level.Index) (t : Mem ℕ) (l r : ℕ) : PartialMove.Reads :=
  tab (0,0) l fun i =>
    if i < r then (i,v.1) else (headAt v (i-r),t (i-r))

def rs (w : Book F) (t : Mem ℕ) := sample w.2 t (rows w) (Level.count w.1)
def cs (w : Book F) (t : Mem ℕ) := sample w.2 t (cols w) (Level.width w.1)

def job (w : Book F) (K : Grid F) (t J : Mem ℕ) : PartialMove.Job F :=
  ((rows w,cols w),source w K,plan w J,rs w t,cs w t)

def getR (x : Cabinet F) := rs (book x) (priority (Level.directory x))
def getC (x : Cabinet F) := cs (book x) (priority (Level.directory x))
def resultGrid (x : Cabinet F) (K : Grid F) :=
  solve (job (book x) K (priority (Level.directory x)) (queue x))

theorem exactGrid (p : Level.Sound n x) (K : Grid F) :
    Exact (rows (book x)) (cols (book x)) (source (book x) K) (schedule x)
      (getR x) (getC x) (resultGrid x K) :=
  exact_result _ _ (computed (positive _) (known p))

theorem read (p : Level.Sound n x) (K : Grid F)
    {a b : ℕ} {i j : Fin n} (u : a < rows (book x)) (v : b < cols (book x))
    (r : getR x a = (i.val,d)) (s : getC x b = (j.val,k))
    (t : min d k ≤ rows (book x)) :
    resultGrid x K a b = evolution x K (min d k) i j := by
  rw [exactGrid p K a u b v (by rw [r];exact small p i) (by rw [s];exact small p j),PartialMove.time,r,s]
  exact congrArg (fun l => evolution x K l i j) (min_eq_right t)

theorem rs_val (e : ink x i) :
    getR x i.val = (i.val,(Level.directory x).1) := by
  rw [getR,rs,sample,tab_in _ _ (short e),
    ite_eq_left (show i.val < Level.count (book x).1 from e)]
  rfl

theorem cs_val (p : Level.Sound n x) (j : Fin n) :
    getC x j.val = (j.val,(Level.directory x).1) := by
  rw [getC,cs,sample,tab_in _ _ (small p j),
    ite_eq_left (j.isLt.trans_eq (to_width p).symm)]
  rfl

theorem rs_lt (q : Slot x) :
    Level.count x + q.val < rows (book x) := by
  have a := q.isLt
  change Level.count x + q.val < Level.count x + (Level.directory x).1 + 1
  omega

theorem cs_lt (q : Slot x) :
    Level.width x + q.val < cols (book x) := by
  have a := q.isLt
  change Level.width x + q.val < Level.width x + (Level.count x + (Level.directory x).1 + 1)
  omega

theorem rs_at (p : Level.Sound n x) (q : Slot x) :
    getR x (Level.count x + q.val) = ((hub p q).val,time q) := by
  rw [getR,rs,sample,tab_in _ _ (rs_lt q),show Level.count (book x).1 = Level.count x from rfl,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,at_time]
  rfl

theorem cs_at (p : Level.Sound n x) (q : Slot x) :
    getC x (Level.width x + q.val) = ((hub p q).val,time q) := by
  rw [getC,cs,sample,tab_in _ _ (cs_lt q),show Level.width (book x).1 = Level.width x from rfl,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,at_time]
  rfl

theorem final_lt (x : Cabinet F) : (Level.directory x).1 ≤ rows (book x) :=
  (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)

theorem end_val (p : Level.Sound n x) (K : Grid F) (e : ink x i) (j : Fin n) :
    resultGrid x K i.val j.val = evolution x K (Level.directory x).1 i j := by
  rw [read p K (short e) (small p j) (rs_val e) (cs_val p j)
    ((min_le_right _ _).trans (final_lt x)),min_self]

theorem row_val (p : Level.Sound n x) (K : Grid F) (q : Slot x) (j : Fin n) :
    resultGrid x K (Level.count x + q.val) j.val = evolution x K (time q) (hub p q) j := by
  rw [read p K (rs_lt q) (small p j) (rs_at p q) (cs_val p j)
    ((min_le_right _ _).trans (final_lt x)),min_eq_left (time_bound q).le]

theorem col_val (p : Level.Sound n x) (K : Grid F) (e : ink x i) (q : Slot x) :
    resultGrid x K i.val (Level.width x + q.val) = evolution x K (time q) i (hub p q) := by
  rw [read p K (short e) (cs_lt q) (rs_val e) (cs_at p q)
    ((min_le_left _ _).trans (final_lt x)),min_eq_right (time_bound q).le]

end Wave
end NR15.Tier.Fold
