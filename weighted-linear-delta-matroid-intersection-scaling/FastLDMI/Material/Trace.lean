import FastLDMI.Material.Scan

/-!
# Correctness at every time, including writes between fan actions
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {T : Tape K n k}

theorem congruence (a : Alt A) (b : Fin n) (r : Fin n → K) :
    adjust b r A = (fork b (-r))ᵀ * A * fork b (-r) := by
  ext i j
  rw [adjust_cell,right_fork,fork_column,fork_column,a.diag,
    a.skew i b,Pi.neg_apply,Pi.neg_apply]
  ring

theorem shift (A : Sq K n) (S : Scheme K k n) (Y : Rect K k n) (t : ℕ)
    (w : List (Ink K n)) :
    current (fill A w) S Y t = fill (current A S Y t) w := by
  let G : Sq K n := of fun i j => ∑ a, if a.val < t then term S Y a i j else 0
  exact (fill_add A G w).symm

namespace Tape
variable (T : Tape K n k)

def path (A : Sq K n) : (t : ℕ) → t ≤ k → Sq K n
  | 0, _ => fill A T.start
  | t+1, h => fill (adjust (T.hub ⟨t,h⟩) (T.scheme.rho ⟨t,h⟩)
      (path A t (by omega))) (T.after ⟨t,h⟩)

def answer (A : Sq K n) := T.path A k le_rfl

theorem alternating (a : Alt A) (t : ℕ) (h : t ≤ k) : Alt (T.path A t h) := by
  induction t with
  | zero => exact fill_alt a _
  | succ t ih => exact fill_alt (adjust_alt _ _ (ih (by omega))) _

theorem change (a : Alt A) (i : Fin k) :
    T.path A (i.val+1) i.isLt =
      fill ((move T.scheme T.hub i)ᵀ * T.path A i.val i.isLt.le *
        move T.scheme T.hub i) (T.after i) := by
  rw [path,congruence (T.alternating a ..)]; rfl

variable {T}

theorem exact_path (z : Serial T.scheme T.hub (T.source A) Y) (t : ℕ) (a : t ≤ k) :
    current (T.ground A t a) T.scheme Y t = T.path A t a := by
  induction t with
  | zero => rw [current_start]; rfl
  | succ t ih =>
    let i : Fin k := ⟨t,a⟩
    have b : current (T.ground A t i.isLt.le) T.scheme Y (t+1) =
        adjust (T.hub i) (T.scheme.rho i) (T.path A t i.isLt.le) := by
      rw [← ih]
      have u (j) : Y i j = current (T.ground A t i.isLt.le) T.scheme Y t (T.hub i) j :=
        z _ _
      ext x y
      rw [show t+1 = i.val+1 from rfl,current_step,term,adjust_cell,u,u]
      dsimp only [i]; ring
    rw [ground,path,shift,b]

theorem exact_row (z : Serial T.scheme T.hub (T.source A) Y) (i : Fin k) :
    Y i = T.path A i.val i.isLt.le (T.hub i) := by
  rw [← exact_path z]
  exact funext (z i)

end Tape
end
end FastLDMI.Material
