import Rank2.Internal.Val
import Rank2.Internal.Contract

/-! Fixed-size matrix expressions, including the determinant by its
permutation formula. For a singular matrix the value of the inverse
agrees with the totalized inverse. No correctness claim on a singular
resolvent will be used. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Frag
open Code Pencil Transfer

variable {A D : Wire} {I J H K : Type} [Field K] [DecidableEq K]

abbrev Form (A : Wire) (I J : Type) := I → J → Code A Scalar

def ev (p : Form A I J) (x : A K) : Matrix I J K := Matrix.of fun i j => val (p i j) x
theorem ev_apply (p : Form A I J) (x : A K) (i : I) (j : J) :
    ev p x i j = val (p i j) x := rfl

def plus (p q : Form A I J) : Form A I J := fun i j => (p i j).add (q i j)
def minus (p q : Form A I J) : Form A I J := fun i j => (p i j).sub (q i j)
def times [Fintype J] [Online.Numbered J] (p : Form A I J) (q : Form A J H) : Form A I H :=
  fun i j => .sumList (fun k => .mul (p i k) (q k j)) (Merge.Formula.indices J)

@[simp] theorem ev_plus (p q : Form A I J) (x : A K) :
    ev (plus p q) x = ev p x + ev q x := rfl
@[simp] theorem ev_minus (p q : Form A I J) (x : A K) :
    ev (minus p q) x = ev p x - ev q x := rfl
@[simp] theorem ev_times [Fintype J] [Online.Numbered J] (p : Form A I J) (q : Form A J H) (x : A K) :
    ev (times p q) x = ev p x * ev q x := by
  ext i j; simp [ev,times,Matrix.mul_apply,val_sumList,Merge.Formula.total]

def only (p : Form A Unit Unit) : Code A Scalar := p () ()
@[simp] theorem val_only (p : Form A Unit Unit) (x : A K) :
    val (only p) x = ev p x () () := rfl

def diag [DecidableEq I] (p : I → Code A Scalar) : Form A I I :=
  fun i j => if i = j then p i else .lit false

@[simp] theorem ev_diag [DecidableEq I] (p : I → Code A Scalar) (x : A K) :
    ev (diag p) x = Matrix.diagonal fun i => val (p i) x := by
  ext i j; by_cases he : i = j <;> simp [ev,diag,he]

def identity [DecidableEq I] : Form A I I := diag fun _ => .lit true
@[simp] theorem ev_identity [DecidableEq I] (x : A K) :
    ev (identity (I := I)) x = 1 := by
  ext i j; by_cases he : i = j <;> simp [identity,he,Matrix.one_apply]

variable [Fintype I] [DecidableEq I] [Online.Numbered I]
def determinant (p : Form A I I) : Code A Scalar :=
  .sumList (fun σ : Equiv.Perm I =>
    let z := prodF (fun i => p (σ i) i)
    if Equiv.Perm.sign σ = 1 then z else .sub (.lit false) z) (Merge.Formula.indices _)

@[simp] theorem val_determinant (p : Form A I I) (x : A K) :
    val (determinant p) x = (ev p x).det := by
  rw [determinant,val_sumList,Merge.Formula.total,Matrix.det_apply']
  refine Finset.sum_congr rfl ?_
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h,ev]

def cofactor (p : Form A I I) (i j : I) : Form A I I :=
  fun l k => if l = j then .lit (decide (k = i)) else p l k

omit [Fintype I] [Online.Numbered I] in
@[simp] theorem ev_cofactor (p : Form A I I) (i j : I) (x : A K) :
    ev (cofactor p i j) x = (ev p x).updateRow j (Pi.single i 1) := by
  ext l k
  by_cases he : l = j <;> simp [ev,cofactor,Matrix.updateRow_apply,Pi.single_apply,he]

def inverse (p : Form A I I) : Form A I I :=
  fun i j => .divide (determinant (cofactor p i j)) (determinant p)

@[simp] theorem ev_inverse (p : Form A I I) (x : A K) :
    ev (inverse p) x = (ev p x)⁻¹ := by
  ext i j
  rw [ev_apply,inverse,val_divide,val_determinant,val_determinant,ev_cofactor,
    Matrix.inv_def,Matrix.smul_apply,Matrix.adjugate_apply,Ring.inverse_eq_inv,
    smul_eq_mul,div_eq_mul_inv,mul_comm]

end Rank2.Internal.Frag
