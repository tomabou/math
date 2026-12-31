import Rank2.Fast.Branch

/-! Output coefficients. Only statically in-range positions of a child
product are read. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Fast
open Polynomial Run

variable {K : Type} [Field K] {n m d u v w i j k b c h t : ℕ} {g : Gauge K}
    {P Q : ℕ[X]} {ε : ℝ}
open Code

def select (l : Fin (2*k)) (off j : ℕ) : Code (Tmp k n) Scalar :=
  if off ≤ j then
    if h : j-off < 2*n then atIdx (atIdx .snd l) ⟨j-off,h⟩ else .lit false
  else .lit false

def rebuild (k n : ℕ) : Code (Tmp k n) (Point (2*(k*n))) :=
  .tab fun j => fixedSum fun i : Fin (2*k) => fixedSum fun l =>
    .mul (get (.seq .fst (.seq .fst .snd)) i l) (select l (n*i.val) j.val)

def rebuildW (k : ℕ) := 2*k*((((4+(4+1)+1)*(2*k)+1+1)*(2*k)+1)+2)

variable [DecidableEq K] {z : Fin (2*k) → K} {W : GridMat k K} {x : Tmp k n K}

theorem select_ok (hh : 2 ≤ h) (hy : ∀ l, Stage.Bounded g h (x.2 l))
    (l : Fin (2*k)) (off j : ℕ) :
    Cell g (select l off j) x (pick (x.2 l) off j) 4 h := by
  unfold select pick peek
  split
  · split
    next ht => exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hy l ⟨_,ht⟩⟩
    · exact (Cell.zero _ _).relax (by decide) hh
  · exact (Cell.zero _ _).relax (by decide) hh

theorem rebuild_ok (hh : 2 ≤ h) (hw : Small g h W) (he : W * Matrix.vandermonde z = 1)
    (a b : Fin (k*n) → K) (hx : x.1.1.2 = fun i j => W i j)
    (hv : ∀ l, x.2 l = conv (blend a (z l)) (blend b (z l)))
    (hy : ∀ l, Stage.Bounded g h (x.2 l)) :
    Meets ((rebuild k n).run (height g) x) (conv a b) (rebuildW k*n) (stageC k*h) ∧
      Stage.Bounded g (stageC k*h) (conv a b) := by
  have hd (i l : Fin (2*k)) : Cell g (get (.seq .fst (.seq .fst .snd)) i l) x (W i l) 4 h :=
    ⟨⟨by change x.1.1.2 i l = W i l; rw [hx],le_rfl,Nat.zero_le _⟩,hw i l⟩
  have entry (j : Fin (2*(k*n))) : Cell g
      (fixedSum fun i : Fin (2*k) => fixedSum fun l =>
        .mul (get (.seq .fst (.seq .fst .snd)) i l) (select l (n*i.val) j.val)) x
      (conv a b j) (((4+(4+1)+1)*(2*k)+1+1)*(2*k)+1) (stageC k*h) := by
    rw [conv_step he]
    simp_rw [← hv]
    have hu := Cell.sum fun i : Fin (2*k) =>
      Cell.sum fun l => (hd i l).mul (select_ok hh hy l (n*i.val) j.val)
    simp only [Fintype.card_fin] at hu
    refine hu.relax le_rfl ?_
    unfold stageC
    have hk : k ≤ k*h := Nat.le_mul_of_pos_right _ (by omega)
    have hk' : k^2 ≤ k^2*h := Nat.le_mul_of_pos_right _ (by omega)
    ring_nf at hk hk' ⊢
    omega
  have h₀ := Cell.vector entry
  rw [show 2*(k*n)*(((4+(4+1)+1)*(2*k)+1+1)*(2*k)+1+2) =
      2*k*(((4+(4+1)+1)*(2*k)+1+1)*(2*k)+1+2)*n by ring] at h₀
  exact h₀

end Rank2.Fast

