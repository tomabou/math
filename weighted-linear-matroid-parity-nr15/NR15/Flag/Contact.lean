import NR15.Flag.Sample
import NR53.MeetSpread

/-! Fast access to inter-child contacts. The NR53 clock system uses a
single stride n both for the number of output rows and the number of
slots. Only the genuine prefix of k slots enters the matrix products. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Contact
open NR53 Contacts PartialMove Nested
variable {F : Type} [Field F] [DecidableEq F]
  {s i j a k : ℕ} {δ : ℝ}

abbrev Request (F : Type) := Batch.Input F × ℕ × ℕ
def scale (x : Request F) := x.2.1
def count (x : Request F) := x.2.2
def row (x : Request F) := Batch.n x.1
def col (x : Request F) := Batch.t x.1
def large (x : Request F) := max (scale x * scale x) (col x)
def bare (x : Request F) : Panel.Order F :=
  (((scale x,count x),large x),x.1.2.2.1,fun _ => x.1.2.1)
def step (x : Request F) := execute x.1.2.1 x.1.2.2.1
def cost (δ : ℝ) (x : Request F) (s : ℕ) := Panel.bill δ (bare x) s
def price (δ : ℝ) (x : Request F) (s : ℕ) := (Batch.layers x.1:ℝ)*cost δ x s

structure Fit (x : Request F) (s : ℕ) : Prop where
  ready : Batch.Ready x.1
  cap : Panel.Limits (scale x) (count x) s
  inside : count x ≤ row x
  height : row x ≤ scale x * scale x
  rest : ∀ t, count x ≤ t → t < row x → ∀ D, change (x.1.2.2.1 t) D = D

variable {x : Request F} (v : Fit x s)
include v

theorem Fit.plan : Panel.Plan (bare x) s := by
  refine ⟨v.cap,le_max_left _ _,?_⟩
  intro j u
  have g := v.ready.known j (u.trans_le v.inside)
  exact ⟨g.1.trans_le (le_max_right ..),g.2.trans_le (le_max_right ..)⟩

theorem Fit.narrow : row x ≤ col x := v.ready.box
theorem Fit.positive : 0 < row x := v.ready.pos
theorem Fit.long : 0 < col x := v.positive.trans_le v.narrow
theorem Fit.le : col x ≤ large x := le_max_right ..

theorem Fit.budget (a : 0 ≤ δ) : 1 ≤ cost δ x s := v.plan.budget a

theorem Fit.area (a : 0 ≤ δ) : (row x:ℝ)*col x ≤ cost δ x s :=
  (mul_le_mul (Nat.cast_le.mpr v.height) (Nat.cast_le.mpr v.le)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (v.plan.area a)

theorem Fit.real (u : k ≤ count x) (l : i < large x) (r : j < large x) :
    Panel.value (bare x) k i j = step x k i j := by
  induction k generalizing i j with
  | zero => rw [Panel.start]; rfl
  | succ t ih =>
    rw [Panel.next (x:=bare x) u l r]
    have g := v.plan.names t u
    change (x.1.2.2.1 (0+t)).1.1 < large x ∧ (x.1.2.2.1 (0+t)).2.1 < large x at g
    rw [zero_add] at g
    change change (x.1.2.2.1 t) (Panel.value (bare x) t) i j +
      (x.1.2.1 i j - x.1.2.1 i j) = change (x.1.2.2.1 t) (step x t) i j
    have a : t ≤ count x := by omega
    simp only [sub_self,add_zero,change,vec,cov,factor,ih a l r,ih a l g.1,ih a g.2 r]

theorem Fit.last (c : count x ≤ k) (d : k ≤ row x) : step x k = step x (count x) := by
  induction k,c using Nat.le_induction with
  | base => rfl
  | succ t u ih =>
    change change (x.1.2.2.1 t) (step x t) = _
    rw [v.rest _ u d]
    exact ih (by omega)


theorem Fit.entry (R C : Mem ℕ) (l : i < row x) (r : j < col x) :
    Panel.Sample.run (bare x,R,C) i j = PartialMove.solve (Batch.task x.1 R C) i j := by
  rw [Panel.Sample.correct (x:=(bare x,R,C)) v.plan (l.trans_le v.height) (r.trans_le v.le),
    Batch.sample v.ready R C l r]
  let m := min (R i) (C j)
  change Panel.value (bare x) (min (count x) m) i j = step x (min (row x) m) i j
  rw [v.real (min_le_left ..) (l.trans_le (v.narrow.trans v.le)) (r.trans_le v.le)]
  rcases le_total (count x) m with h|h
  · rw [min_eq_left h, v.last (le_min v.inside h) (min_le_left (row x) m)]
  rw [min_eq_right h,min_eq_right (h.trans v.inside)]

theorem Fit.layer (a : ℕ) :
    let R := Batch.row x.1 a
    let C := Batch.col x.1 a
    let W := fun _ => row x
    Batch.combine (row x) (col x) R C (Panel.Sample.run (bare x,R,W))
      (Panel.Sample.run (bare x,W,C)) = Batch.layer x.1 a := by
  apply rectangle_congr
  intro i j l r
  rw [v.entry _ _ l r,v.entry _ _ l r]
  rfl

end NR15.Flag.Contact

