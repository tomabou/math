import Rank2.Assembly.Theorem

/-!
# A certificate with row and column indices and a realizing point

For arbitrary fields the point need not exist in the ground field. We
use a projector and a tuple of small matrices. An interpretation of the
point is a tuple of joint eigenvalues on the image of the projector.
This convention has intrinsic meaning without naming irreducible
factors of the auxiliary alphabet polynomial. Over characteristic zero,
the diagonal already gives the answer.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Matrix Polynomial Pencil

variable {n p m k : ℕ} {K L : Type} [Field K] [Field L]

abbrev Record (n p m : ℕ) := Both Index (Both (Mask m) (Both (Mask n) (Mask p)))
abbrev Report (n p m : ℕ) := ℕ × Support m × Support n × Support p
abbrev Cell (k : ℕ) := Mat (Fin k) (Fin k)
abbrev Pack (m k : ℕ) := Both (Cell k) (Table (Fin m) (Cell k))
abbrev Solution (n p m k : ℕ) := Both (Record n p m) (Pack m k)
abbrev Proc (n p m k : ℕ) := Code (Data n p m) (Solution n p m k)

def Names {u r : ℕ} (s : Support u) (I : Fin r ↪ Fin u) :=
  ∀ i, s i = true ↔ i ∈ Set.range I

def Recorded (a : Data n p m K) (y : Report n p m) : Prop :=
  y.1 = Pencil.rank a (Support.all m) ∧ Optimal a y.2.1 ∧
  ∃ (I : Fin y.1 ↪ Fin n) (J : Fin y.1 ↪ Fin p),
    Names y.2.2.1 I ∧ Names y.2.2.2 J ∧ minor a y.2.1 I J ≠ 0

def Realizes (a : Data n p m K) (y : Report n p m) (x : Fin m → K) : Prop :=
  Recorded a y ∧ numeric a (Support.all m) x = y.1 ∧
  (∀ i, x i ≠ 0 ↔ y.2.1 i = true) ∧
  ∃ (I : Fin y.1 ↪ Fin n) (J : Fin y.1 ↪ Fin p),
    Names y.2.2.1 I ∧ Names y.2.2.2 J ∧
    ((atPoint a (Support.all m) x).submatrix I J).det ≠ 0

def Decodes (f : K →+* L) (Z : Pack m k K) (x : Fin m → L) : Prop :=
  ∃ v : Fin k → L, v ≠ 0 ∧ ((Matrix.of Z.1).map f) *ᵥ v = v ∧
    ∀ i, ((Matrix.of (Z.2 i)).map f) *ᵥ v = x i • v

def Valid (a : Data n p m K) (y : Solution n p m k K) : Prop :=
  Recorded a y.1 ∧
  (∀ (L : Type) [Field L] [IsAlgClosed L] (f : K →+* L),
      (∃ x, Decodes f y.2 x) ∧ ∀ x, Decodes f y.2 x → Realizes (extend f a) y.1 x) ∧
  (∀ (_ : CharZero K) (j : Fin k), Realizes a y.1 (fun i => y.2.2 i j j))

def Works (q : Proc n p m k) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := q.run (fun _ => 0) a
    Valid a R.val ∧ R.work ≤ w) ∧
  (∀ a : Data n p m ℚ, let R := q.run bits a
    Valid a R.val ∧ R.work ≤ w ∧ R.peak ≤ P.eval (inputLength a))

def Speed (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (k : ℕ) (_ : 0 < k) (q : Proc n p m k) (w : ℕ),
      Works q w P ∧ (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(7/2+ε))

end Rank2.Primal

