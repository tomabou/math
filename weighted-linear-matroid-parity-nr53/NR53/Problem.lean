import NR53.Machine
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-! Mathematical contract and the representation of a paired input.
The number of columns in the paper is twice the number of pair IDs here. -/

set_option autoImplicit false

namespace NR53
open Matrix Finset Module
variable {F : Type} [Field F] {r p : ℕ}

abbrev Mat (F : Type) (r p : ℕ) := Matrix (Fin r) (Fin p × Bool) F
abbrev Selection (p : ℕ) := Finset (Fin p)

def selected (A : Mat F r p) (J : Selection p) : Matrix (Fin r) (↥J × Bool) F :=
  A.submatrix id (fun j => (j.1.val,j.2))

def Free (A : Mat F r p) (J : Selection p) : Prop :=
  (selected A J).rank = 2 * J.card

def value (w : Fin p → ℤ) (J : Selection p) : ℤ := ∑ i ∈ J, w i

def Optimal (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p) : Prop :=
  Free A J ∧ ∀ K, Free A K → value w K ≤ value w J

theorem free_iff {A : Mat F r p} {J : Selection p} :
    Free A J ↔ LinearIndependent F (selected A J).col := by
  rw [Free,Matrix.rank_eq_finrank_span_cols,linearIndependent_iff_card_eq_finrank_span]
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,Set.finrank]
  rw [Nat.mul_comm]
  exact eq_comm

theorem free_empty (A : Mat F r p) : Free A ∅ := by
  apply free_iff.mpr
  let : IsEmpty (↥(∅ : Selection p) × Bool) := ⟨fun x => notMem_empty _ x.1.property⟩
  exact linearIndependent_empty_type

theorem Free.card_le {A : Mat F r p} {J : Selection p} (h : Free A J) :
    2 * J.card ≤ r := by
  rw [← h]
  simpa only [Fintype.card_fin] using (selected A J).rank_le_card_height

theorem Free.subset {A : Mat F r p} {J K : Selection p} (h : Free A J)
    (sub : K ⊆ J) : Free A K := by
  let f : ↥K × Bool → ↥J × Bool := fun j => (⟨j.1.val,sub j.1.property⟩,j.2)
  apply free_iff.mpr
  apply (free_iff.mp h).comp f
  intro a b e
  exact Prod.ext (Subtype.ext (congrArg (fun t => t.1.val) e)) (congrArg (fun t : ↥J × Bool => t.2) e)

theorem optimal_exists (A : Mat F r p) (w : Fin p → ℤ) :
    ∃ J, Optimal A w J := by
  classical
  let T := univ.filter (Free A)
  have h : T.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _,free_empty A⟩⟩
  obtain ⟨J,hJ,hmax⟩ := exists_max_image T (value w) h
  exact ⟨J,(mem_filter.mp hJ).2,fun K e => hmax K (mem_filter.mpr ⟨mem_univ _,e⟩)⟩

/-- The input contains row count, pair count, rows of field cells, and
signed weights. Cell 2*j+b holds the leg b of the original pair j.
Out-of-range contents are arbitrary. The algorithm is not given W. -/
abbrev Input (F : Type) := (ℕ × ℕ) × (Mem (Mem F) × Mem ℤ)

def leg (b : Bool) : ℕ := if b then 1 else 0

namespace Input
variable (x : Input F)

def rows := x.1.1
def pairs := x.1.2
def matrix : Mat F x.rows x.pairs :=
  Matrix.of fun i j => x.2.1 i.val (2 * j.1.val + leg j.2)
def weight (j : Fin x.pairs) : ℤ := x.2.2 j.val
def bounded (W : ℕ) : Prop := ∀ j, (x.weight j).natAbs ≤ W
def decode (a : Mem Bool) : Selection x.pairs := univ.filter (fun i => a i.val)
def correct (a : Mem Bool) : Prop := Optimal x.matrix x.weight (x.decode a)

/-- Explicit representation theorem, so quantifying over raw inputs loses
no abstract matrices or weights. -/
def pack (A : Mat F r p) (w : Fin p → ℤ) : Input F :=
  ((r,p),
    (fun i j => if hi : i < r then
      if hj : j / 2 < p then A ⟨i,hi⟩ (⟨j/2,hj⟩,decide (j%2 = 1)) else 0
      else 0),
    (fun j => if h : j < p then w ⟨j,h⟩ else 0))

@[simp] theorem pack_matrix (A : Mat F r p) (w : Fin p → ℤ) :
    (pack A w).matrix = A := by
  change (Matrix.of fun (i : Fin r) (j : Fin p × Bool) =>
    (pack A w).2.1 i.val (2*j.1.val + leg j.2)) = A
  ext i j
  rcases j with ⟨j,b⟩
  cases b <;> simp only [pack,Matrix.of_apply,leg, Bool.false_eq_true, ite_false, ite_true,
    dite_eq_left i.isLt] <;> simp [Nat.mul_add_div, j.isLt]

@[simp] theorem pack_weight (A : Mat F r p) (w : Fin p → ℤ) :
    (pack A w).weight = w := by
  change (fun j : Fin p => if h : j.val < p then w ⟨j.val,h⟩ else 0) = w
  funext j
  rw [dite_eq_left j.isLt]

end Input

def logFactor (n : ℕ) : ℕ := Nat.log 2 (n + 2)

noncomputable def Within (ε : ℝ) (C d r p W t : ℕ) : Prop :=
  if r = 0 ∨ p = 0 then t ≤ C
  else (t : ℝ) ≤ (C : ℝ) * (2 * p) * (r : ℝ) ^ ((5:ℝ)/3 + ε) *
    (logFactor (2*p+r) : ℝ)^d * (logFactor W : ℝ)

variable [DecidableEq F]

/-- The requested uniform statement. Θ(log(W+2)) is expressed with an
integer logarithm. No numerical promise on W in terms of p is used. -/
def Goal (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Prop :=
  ∃ (program : Code F (Input F) (Mem Bool)) (C d : ℕ), 0 < C ∧
    ∀ (x : Input F) (W : ℕ), x.bounded W →
      ∃! result : Mem Bool × ℕ, Returns program x result.1 result.2 ∧
        x.correct result.1 ∧ Within ε C d x.rows x.pairs W result.2

def Target : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ε : ℝ), 0 < ε → Goal F ε

theorem goal_of_computes {f : Input F → Mem Bool} {bound : Input F → ℕ}
    {ε : ℝ} {C d : ℕ} (pos : 0 < C) (code : Computes F f bound)
    (correct : ∀ x : Input F, x.correct (f x))
    (cost : ∀ (x : Input F) W, x.bounded W → Within ε C d x.rows x.pairs W (bound x)) :
    Goal F ε := by
  obtain ⟨p,hp⟩ := code
  refine ⟨p,C,d,pos,fun x W hw => ⟨p.run x,⟨rfl,?_,?_⟩,fun _ h => Eq.symm h.1⟩⟩
  · rw [(hp x).1]
    exact correct x
  · have h := cost x W hw
    unfold Within at h ⊢
    by_cases z : x.rows = 0 ∨ x.pairs = 0 <;> simp only [z,ite_true,ite_false] at h ⊢
    · exact le_trans (hp x).2 h
    · exact le_trans (Nat.cast_le.mpr (hp x).2) h

end NR53
