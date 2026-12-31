import Rank2.Internal.Border
import Rank2.Internal.Relay

/-! Coefficients for the two rank-one interfaces. One free scalar
per direction can be chosen to make both marker diagonals scalar. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

abbrev Row (K : Type) := Matrix Unit (Fin 2) K
abbrev Col (K : Type) := Matrix (Fin 2) Unit K

variable {K : Type} [Field K] {m : ℕ}
    {M N R V : Mat2 K} {W : Cells m K} {i z u w : Fin m}
    {a f r : Left m K} {b c g : Right m K} {C : Mid m K}
    {F G : Frames m K}

def src : Col K := Matrix.of fun i _ => if i = 0 then 1 else 0
def snk : Row K := Matrix.of fun _ j => if j = 0 then 0 else 1
def column (x y : K) : Col K := Matrix.of fun p _ => if p = 0 then x else y
def line (x y : K) : Row K := Matrix.of fun _ p => if p = 0 then x else y

def baseC (M R : Mat2 K) := column (R 0 0 - M 0 0) (R 1 0)
def baseR (M N : Mat2 K) := line (N 1 0 / M 1 0) ((N 1 1 - M 1 1) / M 1 0)
def feedF (N : Mat2 K) (q : K) := line (N 0 0) (N 0 1-q)
def feedG (M R : Mat2 K) (q : K) := column (R 0 1-(M 0 1-q)) (R 1 1)

theorem border_rank (R M N : Mat2 K) (q : K) :
    form R M N - src * feedF N q - feedG M R q * snk = baseC M R * baseR M N := by
  ext p l
  fin_cases p <;> fin_cases l <;>
    simp [form,src,snk,baseC,baseR,feedF,feedG,line,column,Matrix.mul_apply,div_eq_mul_inv] <;> ring

theorem border_diag (D M N : Mat2 K) (q r : K)
    (h : M 1 1 - (N 0 0 + (D 1 1 - D 0 0)) = 0)
    (h' : D 0 1 - N 0 1 = q - r) :
    D 1 0 = 0 →
    D - src * feedF N r - feedG M M q * snk = (D 1 1 - M 1 1) • 1 := by
  intro hd
  ext p l
  fin_cases p <;> fin_cases l <;>
    simp [src,snk,feedF,feedG,column,line,Matrix.mul_apply,hd] <;> first | linear_combination h | linear_combination h'

theorem marker_eqs (h' : N 1 0 ≠ 0) :
    (snk : Row K) * baseC M M = M 1 0 • (1 : Val1 K) ∧
    baseR N N * (src : Col K) = 1 ∧ baseR N N * baseC M M = 0 := by
  constructor
  · ext i j; simp [Matrix.mul_apply,snk,baseC,column,Fin.sum_univ_two]
  constructor <;> ext i j <;> simp [Matrix.mul_apply,src,baseC,baseR,column,line,Fin.sum_univ_two,h']

def loadCol (F : Frames m K) (c : Fin m → Col K) : Right m K :=
  Matrix.of fun x l => (F x.1 * c x.1) x.2 l

def loadRow (G : Frames m K) (r : Fin m → Row K) : Left m K :=
  Matrix.of fun l x => (r x.1 * G x.1) l x.2

theorem loadCol_ok (hf : Framed a b (Support.all m) F G) (c : Fin m → Col K) (i : Fin m) :
    G i * col (loadCol F c) i = c i := by
  change G i * (F i * c i) = _
  rw [← Matrix.mul_assoc,mul_eq_one_comm.mp (hf.inv i rfl),Matrix.one_mul]

theorem loadRow_ok (hf : Framed a b (Support.all m) F G) (r : Fin m → Row K) (i : Fin m) :
    row (loadRow G r) i * F i = r i := by
  change r i * G i * F i = _
  rw [Matrix.mul_assoc,mul_eq_one_comm.mp (hf.inv i rfl),Matrix.mul_one]

theorem frame_src (hf : Framed a b (Support.all m) F G) (i : Fin m) :
    G i * col b i = src := by
  ext p l; cases l; exact hf.inputs rfl p

theorem frame_snk (hf : Framed a b (Support.all m) F G) (i : Fin m) :
    row a i * F i = snk := by
  rw [hf.output_mul rfl]
  ext l p
  have ht : G i * F i = 1 := mul_eq_one_comm.mp (hf.inv i rfl)
  have hi := congrFun (congrFun ht 1) p
  simp only [snk,Matrix.of_apply,Matrix.submatrix_apply,id_eq,Matrix.mul_apply,Matrix.one_apply] at hi ⊢
  fin_cases p <;> exact hi

theorem block_closed (a : Left m K) (C : Mid m K) (b : Right m K) (f : Left m K)
    (g : Right m K) (i j : Fin m) :
    block (closed a C b f g) i j =
      block C i j - col b i * row f j - col g i * row a j := by
  ext p q; simp [closed,Matrix.mul_apply]

theorem cells_closed (hf : Framed a b (Support.all m) F G)
    (C : Mid m K) (f : Fin m → Row K) (g : Fin m → Col K) (i j : Fin m) :
    cells F (closed a C b (loadRow G f) (loadCol F g)) G i j =
    cells F C G i j - src * f j - g i * snk := by
  rw [cells,block_closed,Matrix.mul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
    ← Matrix.mul_assoc (G i) (col b i),← Matrix.mul_assoc (G i) (col (loadCol F g) i),
    Matrix.mul_assoc _ (row (loadRow G f) j),Matrix.mul_assoc _ (row a j),
    frame_src hf,frame_snk hf,loadCol_ok hf,loadRow_ok hf]
  rfl

end Rank2.Internal.Cut

