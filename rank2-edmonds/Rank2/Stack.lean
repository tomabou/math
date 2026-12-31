import Rank2.CompileCore

/-! From the supplied coefficient factors to the two thin matrices.
The same rearrangement is used for the algorithm and the symbolic rank identity. -/
set_option autoImplicit false
noncomputable section
namespace Rank2

abbrev Line (m : ℕ) := Fin m × Fin 2
abbrev Box (m : ℕ) := Line m ⊕ Line m
abbrev Big (n p m : ℕ) := Compress.Dense (Fin n) (Fin p) (Line m)
abbrev Buf (m : ℕ) := Compress.Buffer (Line m)
abbrev Basic (m : ℕ) (K : Type) := Compress.Core (Line m) K

def extent (n p m : ℕ) := 1 + n + p + m
def width (m : ℕ) := 1 + m

@[simp] theorem line_size (m : ℕ) : Fintype.card (Line m) = m*2 := by simp [Line]
@[simp] theorem box_size (m : ℕ) : Fintype.card (Box m) = m*4 := by
  simp [Box]
  omega

namespace Pencil
open Matrix Run Code Compress

variable {n p m N b : ℕ} {K L : Type} [Field K] [Field L] {g : Gauge K}

def base (a : Data n p m K) : Matrix (Fin n) (Fin p) K := Matrix.of a.1
def u (a : Data n p m K) : Matrix (Fin n) (Line m) K :=
  Matrix.of fun i q => a.2.1 q.1 i q.2
def v (a : Data n p m K) : Matrix (Line m) (Fin p) K :=
  Matrix.of fun q j => a.2.2 q.1 q.2 j

def scales (x : Fin m → K) : Matrix (Line m) (Line m) K :=
  Matrix.diagonal fun q => x q.1

def masked (s : Support m) (x : Fin m → K) : Fin m → K :=
  fun i => if s i then x i else 0

theorem atPoint_formula (a : Data n p m K) (s : Support m) (x : Fin m → K) :
    atPoint a s x = base a + u a * scales (masked s x) * v a := by
  ext i j
  simp only [atPoint, base, scales, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.diagonal_apply, masked, u,v]
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  cases h : s k
  · simp [h]
  · simp [h,entry]
    ring

def liftHom (m : ℕ) (K : Type) [Field K] : K →+* FractionRing (Pol m K) :=
  (algebraMap (Pol m K) (FractionRing (Pol m K))).comp MvPolynomial.C

def generic (s : Support m) (K : Type) [Field K] : Fin m → FractionRing (Pol m K) :=
  fun i => if s i then algebraMap (Pol m K) _ (MvPolynomial.X i) else 0

theorem symbolic_formula (a : Data n p m K) (s : Support m) :
    (symbolic a s).map (algebraMap (Pol m K) (FractionRing (Pol m K))) =
      (base a).map (liftHom m K) +
        (u a).map (liftHom m K) * scales (generic s K) * (v a).map (liftHom m K) := by
  apply Matrix.ext
  intro i j
  simp only [symbolic, base, Matrix.map_apply, scales, Matrix.add_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, liftHom, u, v, RingHom.comp_apply, map_add,
    map_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases h : s k
  · simp [generic,h]
  · simp [generic,h,entry]
    ring

def reducedRank (B : Basic m K) (s : Support m) : ℕ :=
  ((B.map (liftHom m K)).value (scales (generic s K))).rank

theorem rank_reduction {a : Data n p m K} {r : ℕ} {B : Basic m K}
    (h : Universal (base a) (u a) (v a) r B) (s : Support m) :
    2*m + rank a s = r + reducedRank B s := by
  unfold rank fracRank
  rw [symbolic_formula, Nat.mul_comm 2, ← line_size]
  exact h _ (liftHom m K) _

def InputBound (g : Gauge K) (b : ℕ) (a : Data n p m K) : Prop :=
  Small g b (base a) ∧ Small g b (u a) ∧ Small g b (v a)

def stack : Code (Data n p m) (Big n p m) :=
  .pair .fst (.pair
    (matrix fun i q => get (atIdx (.seq .snd .fst) q.1) i q.2)
    (matrix fun q j => get (atIdx (.seq .snd .snd) q.1) q.2 j))

theorem stack_meets [DecidableEq K] (g : Gauge K) (a : Data n p m K)
    (hn : 0 < N) (hi : n ≤ N) (hj : p ≤ N) (hl : m*2 ≤ N) :
    Meets (stack.run (height g) a) (base a,u a,v a) (26*(N*N)) 0 := by
  have hf : Meets ((Code.fst : Code (Data n p m) _).run (height g) a) (base a) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu : Reads g (matrix fun i q => get (atIdx (.seq .snd .fst) q.1) i q.2) a (u a)
      (13*(N*N)) 0 := by
    refine Reads.weaken (w := matCost (Fintype.card (Fin n)) (Fintype.card (Line m)) 6)
      (H := 0) ?_ (area hn (by simpa using hi) (by simpa using hl) (by decide)) le_rfl
    exact matrix_meets (fun i q => ⟨rfl,le_rfl,le_rfl⟩)
  have hv : Reads g (matrix fun q j => get (atIdx (.seq .snd .snd) q.1) q.2 j) a (v a)
      (13*(N*N)) 0 := by
    refine Reads.weaken (w := matCost (Fintype.card (Line m)) (Fintype.card (Fin p)) 6)
      (H := 0) ?_ (area hn (by simpa using hl) (by simpa using hj) (by decide)) le_rfl
    exact matrix_meets (fun q j => ⟨rfl,le_rfl,le_rfl⟩)
  unfold Reads at hu hv
  exact (pair_meets hf (pair_meets hu hv)).weaken (by omega) le_rfl

end Pencil
end Rank2
