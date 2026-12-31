import Rank2.Internal.Push

/-! Constant-width two-by-two polynomial circuits. The same syntax
can be used both for existential guards and to emit coefficient arrays. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.SquareF

abbrev Form (A : Wire) := Fin 2 → Fin 2 → PowerF A

variable {K : Type} [Field K] [DecidableEq K] {A : Wire} {n m : ℕ} {P Q : Form A}
    {v : PowerF A}

def unit (A : Wire) : Form A :=
  fun i j => .fixed (.lit (decide (i = j)))

def ev (P : Form A) (u : A K) (t : K) : Mat2 K := Matrix.of fun i j => (P i j).atValue u t

def plus (P Q : Form A) : Form A := fun i j => .add (P i j) (Q i j)

def times (P Q : Form A) : Form A :=
  fun i j => .add (.mul (P i 0) (Q 0 j)) (.mul (P i 1) (Q 1 j))

def scale (a : PowerF A) (P : Form A) : Form A := fun i j => .mul a (P i j)

def adj (P : Form A) : Form A := fun i j =>
  if i = j then P (1-i) (1-j) else .sub (.fixed (.lit false)) (P i j)

def trace (P : Form A) : PowerF A := .add (P 0 0) (P 1 1)

def det (P : Form A) : PowerF A := .sub (.mul (P 0 0) (P 1 1)) (.mul (P 0 1) (P 1 0))

@[simp] theorem ev_cell (P : Form A) (u : A K) (t : K) (i j : Fin 2) :
    (P i j).atValue u t = ev P u t i j := rfl

@[simp] theorem ev_unit (u : A K) (t : K) : ev (unit A) u t = 1 := by
  ext i j; by_cases h : i = j <;> simp [ev,unit,h,Matrix.one_apply]

@[simp] theorem ev_plus (P Q : Form A) (u : A K) (t : K) :
    ev (plus P Q) u t = ev P u t + ev Q u t := by
  ext i j; simp only [ev,Matrix.of_apply,plus,PowerF.at_add,Matrix.add_apply]

@[simp] theorem ev_times (P Q : Form A) (u : A K) (t : K) :
    ev (times P Q) u t = ev P u t * ev Q u t := by
  ext i j
  simp only [ev,Matrix.of_apply,times,PowerF.at_add,PowerF.at_mul,Matrix.mul_apply,Fin.sum_univ_two]

@[simp] theorem ev_scale (v : PowerF A) (P : Form A) (u : A K) (t : K) :
    ev (scale v P) u t = v.atValue u t • ev P u t := by
  ext i j; simp only [ev,Matrix.of_apply,scale,PowerF.at_mul,Matrix.smul_apply,smul_eq_mul]

@[simp] theorem ev_adj (P : Form A) (u : A K) (t : K) :
    ev (adj P) u t = (ev P u t).adjugate := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [ev,adj,Matrix.of_apply,
      Matrix.adjugate_fin_two] <;> norm_num

@[simp] theorem ev_trace (P : Form A) (u : A K) (t : K) :
    (trace P).atValue u t = (ev P u t).trace := by
  rw [trace,PowerF.at_add,Matrix.trace_fin_two]; rfl

@[simp] theorem ev_det (P : Form A) (u : A K) (t : K) :
    (det P).atValue u t = (ev P u t).det := by
  rw [det,PowerF.at_sub,PowerF.at_mul,PowerF.at_mul,Matrix.det_fin_two]; rfl

def Deg (P : Form A) (n : ℕ) := ∀ i j, (P i j).bound ≤ n

theorem unit_deg (A : Wire) : Deg (unit A) 0 := fun _ _ => le_rfl

theorem Deg.plus (h : Deg P n) (g : Deg Q m) : Deg (plus P Q) (max n m) :=
  fun i j => max_le_max (h i j) (g i j)

theorem Deg.times (h : Deg P n) (g : Deg Q m) : Deg (times P Q) (n+m) :=
  fun i j => max_le (Nat.add_le_add (h i 0) (g 0 j)) (Nat.add_le_add (h i 1) (g 1 j))

theorem Deg.scale (h : Deg P n) (g : v.bound ≤ m) : Deg (scale v P) (m+n) :=
  fun i j => Nat.add_le_add g (h i j)

theorem Deg.adj (h : Deg P n) : Deg (adj P) n := by
  intro i j
  rw [SquareF.adj]
  split
  · apply h
  · exact max_le (Nat.zero_le _) (h _ _)

theorem Deg.trace (h : Deg P n) : (trace P).bound ≤ n :=
  max_le (h 0 0) (h 1 1)

theorem Deg.det (h : Deg P n) : (det P).bound ≤ n+n :=
  max_le (Nat.add_le_add (h 0 0) (h 1 1)) (Nat.add_le_add (h 0 1) (h 1 0))

end Rank2.Internal.SquareF
