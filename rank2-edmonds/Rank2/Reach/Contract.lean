import Rank2.Stage

/-! Interfaces for the local reachability calculation. The mathematical
predicate is evaluated over a function field. Its test matrix and witnesses
are constructed over the supplied field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]

def Silent (L : Matrix I (Line m) K) (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K) :=
  let f := liftHom m K
  L.map f * res (C.map f) (scales (generic (Support.all m) K)) * R.map f = 0

def mask (s : Support m) (K : Type) [Field K] : Matrix (Line m) (Line m) K :=
  diagonal fun i => if s i.1 then 1 else 0

def Live (L : Matrix I (Line m) K) :=
  ∀ i : Fin m, L.submatrix id (Prod.mk i) ≠ 0

def Apart [Fintype I] (L : Matrix I (Line m) K) (s : Support m) :=
  ∀ i j, s i = true → s j = false →
    2 ≤ (fromCols (L.submatrix id (Prod.mk i)) (L.submatrix id (Prod.mk j))).rank

def TestMatrix (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K) (Y : Matrix (Line m) (Line m) K) :=
  ∀ (I : Type) (L : Matrix I (Line m) K), L*Y = 0 ↔ Silent L C R

def Samples (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K) (Y : Matrix (Line m) (Line m) K)
    (x : (Line m) → Fin m → K) :=
  ∀ i, regular C (scales (x i)) ∧
    (Y.col i = 0 ∨ ∃ j, Y.col i = (res C (scales (x i)) * R).col j)

abbrev Build (d m : ℕ) (J : Type) :=
  Code (Both (Point d) (Both (Mat (Line m) (Line m)) (Mat (Line m) J)))
    (Both (Mat (Line m) (Line m)) (Table (Line m) (Point m)))

def Finds (q : Build d m J) (w : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ) (z : Fin d → K)
    (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K),
    Stage.Alphabet g b z → Small g h C → Small g h R →
    ∃ (Y : Matrix (Line m) (Line m) K) (x : (Line m) → Fin m → K),
      Meets (q.run (height g) (z,C,R)) (Y,x) w (P.eval (b+h+d+m)) ∧
      Small g (P.eval (b+h+d+m)) Y ∧ (∀ i, Stage.Bounded g (P.eval (b+h+d+m)) (x i)) ∧
      TestMatrix C R Y ∧ Samples C R Y x

def Speed :=
  ∃ (l D : ℕ) (P : ℕ[X]), ∀ d m : ℕ, l*(width m)^2 ≤ d →
    ∀ (J : Type) [Fintype J], Fintype.card J ≤ 4*width m →
      ∃ q : Build d m J, Finds q (D*(width m)^6) P

def ShortRows (L : Matrix I (Line m) K) (Y : Matrix (Line m) (Line m) K) : Set ((Line m) → K) :=
  {v | Matrix.replicateRow Unit v * Y = 0 ∧
    ((∃ i, v = Pi.single i 1) ∨
     ∃ (s : Support m) (i : I), v = (L * mask s K).row i)}

structure Structure : Prop where
  split : ∀ {K I J : Type} [Field K] [Fintype I] {m : ℕ}
    {L : Matrix I (Line m) K} {C : Matrix (Line m) (Line m) K} {R : Matrix (Line m) J K} {s : Support m},
    Live L → Apart L s → Silent L C R → Silent L C (mask s K * R)
  cross : ∀ {K I J : Type} [Field K] [Fintype I] {m : ℕ}
    {L : Matrix I (Line m) K} {C : Matrix (Line m) (Line m) K} {R : Matrix (Line m) J K} {s : Support m} {x : Fin m → K},
    Live L → Apart L s → Silent L C R →
    (∀ i, s i = true → x i = 0) → regular C (scales x) →
    Silent L C (mask s K * C * res C (scales x) * R)
  rows : ∀ {K I J : Type} [Field K] {m : ℕ}
    {L : Matrix I (Line m) K} {C : Matrix (Line m) (Line m) K} {R : Matrix (Line m) J K} {Y : Matrix (Line m) (Line m) K},
    Live L → TestMatrix C R Y → L*Y = 0 →
    ∀ v, Matrix.replicateRow Unit v * Y = 0 → v ∈ Submodule.span K (ShortRows L Y)

end Rank2.Reach
