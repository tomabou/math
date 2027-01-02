import NR15.Flag.Tiles

/-! Cumulative point updates are folded into the affine constants of
the row and column reads. The offline algorithm for fixed starting data
then applies unchanged to the drift alone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Panel
open NR53 PartialMove Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {h k s n i j t : ℕ} {δ : ℝ}

abbrev Order (F : Type) := ((ℕ × ℕ) × ℕ) × Mem (Op F) × Mem (Grid F)
def half (x : Order F) := x.1.1.1
def rows (x : Order F) := half x * half x
def cols (x : Order F) := x.1.2
def length (x : Order F) := x.1.1.2
def op (x : Order F) := x.2.1
def base (x : Order F) := x.2.2

def blank (F : Type) [Field F] : Op F := outer (fun _ => 0) (fun _ => 0)
def pack (n : ℕ) (a : Op F) (D : Grid F) : Op F :=
  ((a.1.1,tab 0 n (vec a D),a.1.2.2),(a.2.1,tab 0 n (cov a D),a.2.2.2))
def list (x : Order F) :=
  tab (blank F) (length x) (fun i => pack (cols x) (op x i) (base x i))
def delta (x : Order F) := execute (fun _ _ => 0) (list x)
def value (x : Order F) (t i j : ℕ) := base x t i j + delta x t i j

structure Plan (x : Order F) (s : ℕ) : Prop where
  cap : Limits (half x) (length x) s
  flat : rows x ≤ cols x
  names : Known (op x) 0 (length x) (cols x)

variable {x : Order F}

theorem packed (u : t < length x) :
    list x t = pack (cols x) (op x t) (base x t) := tab_in _ _ u

theorem col_at (u : t < length x) (l : i < cols x) :
    vec (list x t) (delta x t) i = vec (op x t) (value x t) i := by
  rw [packed u]
  simp only [pack,vec,factor,tab_in _ _ l,value]
  ring

theorem row_at (u : t < length x) (l : j < cols x) :
    cov (list x t) (delta x t) j = cov (op x t) (value x t) j := by
  rw [packed u]
  simp only [pack,cov,factor,tab_in _ _ l,value]
  ring

theorem start (x : Order F) : value x 0 = base x 0 := by
  funext i j
  simp [value,delta,execute]

theorem next (u : t < length x) (l : i < cols x) (r : j < cols x) :
    value x (t+1) i j = change (op x t) (value x t) i j +
      (base x (t+1) i j - base x t i j) := by
  have a : delta x (t+1) = change (list x t) (delta x t) := rfl
  rw [value,a,change,col_at u l,row_at u r,change]
  simp only [value]
  ring

def factors (x : Order F) := result (length x) (cols x) (fun _ _ => 0) (list x)

theorem Plan.wide (v : Plan x s) : 0 < cols x :=
  (Nat.mul_pos v.cap.pos v.cap.pos).trans_le v.flat

theorem Plan.known (v : Plan x s) : Known (list x) 0 (length x) (cols x) := by
  intro i hi
  have q := v.names i hi
  rw [zero_add] at q ⊢
  rw [packed hi]
  exact q

theorem Plan.found (v : Plan x s) :
    Factors (fun _ _ => 0) (list x) 0 (length x) (cols x) (factors x) :=
  computed v.wide v.known

theorem Plan.col (v : Plan x s) (u : t < length x) (l : i < cols x) :
    (factors x).1 t i = vec (op x t) (value x t) i := by
  rw [v.found.col _ u _ l,zero_add]
  exact col_at u l

theorem Plan.row (v : Plan x s) (u : t < length x) (r : j < cols x) :
    (factors x).2 t j = cov (op x t) (value x t) j := by
  rw [v.found.row _ u _ r,zero_add]
  exact row_at u r


def transpose (x : Order F) (u : Pair F) :=
  rectangle (rows x) (length x) (fun i t => u.1 t i)
def job (x : Order F) (u : Pair F) : NR53.Job F :=
  ((rows x,length x),transpose x u,u.2)
def applyTo (x : Order F) (u : Pair F) := wide (job x u) (cols x)
def add (x : Order F) (V : Grid F) :=
  rectangle (rows x) (cols x) (fun i j => base x (length x) i j + V i j)
def assemble (x : Order F) (u : Pair F) := add x (applyTo x u)
def finish (x : Order F) := assemble x (factors x)

theorem Plan.delta (v : Plan x s) (l : i < rows x) (r : j < cols x) :
    applyTo x (factors x) i j = Panel.delta x (length x) i j := by
  have a := v.found.sum le_rfl (l.trans_le v.flat) r
  rw [zero_add,execute,zero_add] at a
  rw [applyTo,NR53.wide,job,rectangle_in _ l r,dot]
  dsimp only
  refine Eq.trans ?_ a.symm
  apply sum_congr rfl
  intro t _
  rw [transpose,rectangle_in _ l t.isLt]

theorem Plan.correct (v : Plan x s) (l : i < rows x) (r : j < cols x) :
    finish x i j = value x (length x) i j := by
  rw [finish,assemble,add,rectangle_in _ l r,v.delta l r]
  rfl

theorem Plan.area (v : Plan x s) (a : 0 ≤ δ) :
    (rows x:ℝ)*cols x ≤ fee δ (half x) s (cols x) := v.cap.area a _

theorem Plan.tall (v : Plan x s) : 0 < rows x :=
  Nat.mul_pos v.cap.pos v.cap.pos

theorem Plan.budget (v : Plan x s) (a : 0 ≤ δ) :
    1 ≤ fee δ (half x) s (cols x) := (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr v.tall) (Nat.one_le_cast.mpr v.wide)).trans (v.area a)

theorem Plan.panel (v : Plan x s) (a : 0 ≤ δ) :
    (length x:ℝ) ≤ fee δ (half x) s (cols x) ∧
    (cols x:ℝ) ≤ fee δ (half x) s (cols x) ∧
    (length x:ℝ)*cols x ≤ fee δ (half x) s (cols x) :=
  box_le v.tall v.wide v.cap.inner le_rfl (v.area a)

end NR15.Flag.Panel

