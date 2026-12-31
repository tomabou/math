import Rank2.Fast.Cell
import Rank2.Fast.Interpolate

/-! A branch of a fixed-radix bilinear convolution. All k-dependent
constants are kept explicit until the radix is fixed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

abbrev Square (k : ℕ) := Mat (Fin (2*k)) (Fin (2*k))
abbrev Key (k : ℕ) := Both (Point (2*k)) (Square k)
abbrev Pair (n : ℕ) := Both (Point n) (Point n)
abbrev Inp (k n : ℕ) := Both (Key k) (Pair n)
abbrev MulProc (k n : ℕ) := Code (Inp k n) (Point (2*n))
abbrev Mixed (k n : ℕ) := Table (Fin (2*k)) (Point (2*n))
abbrev Tmp (k n : ℕ) := Both (Inp k (k*n)) (Mixed k n)

def chunk (a : Code (Inp k (k*n)) (Point (k*n))) (l : Fin (2*k)) (j : Fin n) :
    Code (Inp k (k*n)) Scalar :=
  fixedSum fun i : Fin k =>
    .mul (Fast.pow (atIdx (.seq .fst .fst) l) i.val) (atIdx a (finProdFinEquiv (i,j)))

def branch (l : Fin (2*k)) : Code (Inp k (k*n)) (Inp k n) :=
  .pair .fst (.pair (.tab (chunk (.seq .snd .fst) l)) (.tab (chunk (.seq .snd .snd) l)))

variable [DecidableEq K] {z : Fin (2*k) → K} {W : GridMat k K}
    {a a' : Fin (k*n) → K}

def stageC (k : ℕ) := (10*(k+1))^2
def chunkW (k : ℕ) := ((3*k+1+(2+1))+1)*k+1
def branchW (k : ℕ) := 2*(chunkW k+2)

theorem chunk_ok {x : Inp k (k*n) K}
    (hx : x.1.1 = z) (hh : 2 ≤ h) (hz : Stage.Bounded g h z) (ha : Stage.Bounded g h a)
    {p : Code (Inp k (k*n)) (Point (k*n))} (hp : Meets (p.run (height g) x) a 0 0)
    (l : Fin (2*k)) (j : Fin n) :
    Cell g (chunk p l j) x (blend a (z l) j) (chunkW k) (stageC k*h) := by
  have h₀ : Cell g (atIdx (.seq .fst .fst) l) x (z l) 2 h :=
    ⟨⟨by change x.1.1 l = z l; rw [hx],le_rfl,Nat.zero_le _⟩,hz l⟩
  have h₁ (i : Fin k) : Cell g (Fast.pow (atIdx (.seq .fst .fst) l) i.val) x
      (z l^i.val) (3*k+1) ((h+2)*k+2) :=
    (h₀.pow i.val).relax (by omega) (Nat.add_le_add_right (Nat.mul_le_mul_left _ i.isLt.le) _)
  have h₂ (i : Fin k) : Cell g (atIdx p (finProdFinEquiv (i,j))) x (block a i j) 2 h :=
    ⟨(atIdx_meets _ hp).weaken le_rfl (Nat.zero_le _),ha _⟩
  have he := Cell.sum fun i => (h₁ i).mul (h₂ i)
  rw [Fintype.card_fin] at he
  refine he.relax le_rfl ?_
  unfold stageC
  have hk : k ≤ k*h := Nat.le_mul_of_pos_right _ (by omega)
  have hk' : k^2 ≤ k^2*h := Nat.le_mul_of_pos_right _ (by omega)
  ring_nf at hk hk' ⊢
  omega

theorem branch_ok (hh : 2 ≤ h) (hz : Stage.Bounded g h z)
    (ha : Stage.Bounded g h a) (ha' : Stage.Bounded g h a') (W : GridMat k K)
    (l : Fin (2*k)) :
    let x : Inp k (k*n) K := ((z,fun i j => W i j),a,a')
    Meets ((branch l).run (height g) x)
      ((z,fun i j => W i j),blend a (z l),blend a' (z l)) (branchW k*n) (stageC k*h) ∧
      Stage.Bounded g (stageC k*h) (blend a (z l)) ∧
      Stage.Bounded g (stageC k*h) (blend a' (z l)) := by
  let x : Inp k (k*n) K := ((z,fun i j => W i j),a,a')
  have e : Meets ((Code.fst : Code (Inp k (k*n)) _).run (height g) x) (z,fun i j => W i j) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he : Meets ((.seq .snd .fst : Code (Inp k (k*n)) _).run (height g) x) a 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he' : Meets ((.seq .snd .snd : Code (Inp k (k*n)) _).run (height g) x) a' 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨h₁,hb⟩ := Cell.vector (chunk_ok (x := x) (n := n) rfl hh hz ha he l)
  obtain ⟨h₂,hb'⟩ := Cell.vector (chunk_ok (x := x) (n := n) rfl hh hz ha' he' l)
  have hw := pair_meets e (pair_meets h₁ h₂)
  rw [zero_add,← two_mul, mul_left_comm, Nat.zero_max,max_self] at hw
  rw [mul_comm n (2*_ )] at hw
  exact ⟨hw,hb,hb'⟩

end Rank2.Fast

