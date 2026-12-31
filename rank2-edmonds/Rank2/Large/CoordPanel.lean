import Rank2.Large.Order
import Rank2.Large.PutMask
import Rank2.Large.CoordBook
import Rank2.Large.Rewrite
import Rank2.Large.Scheme

/-! The square panel budget leaves room for constructing both directions
of its address map and filtering the selected slots. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.CompactIndex
open Matrix Run Code Flow Finset
variable {m n w H D : ℕ} {K : Type} [Field K] [DecidableEq K] {W : Wire}
  {G : Finset (Fin m)}

def countLines (G : Finset (Fin m)) := Fintype.card (Line G.card)

theorem charges (e : Scheme n w H D) (hk : countLines G ≤ n) :
    fee G.card + countLines G*4 +
      matCost (countLines G) (countLines G) 4 + Rewrite.cost (countLines G) ≤ 2*w := by
  have h₁ := Nat.mul_le_mul hk hk
  have h₂ := e.area
  unfold countLines at *
  rw [line_size] at h₁ ⊢
  unfold fee matCost Rewrite.cost
  nlinarith [Nat.le_self_pow (show 2 ≠ 0 by decide) G.card]

theorem panel_ok (G : Finset (Fin m)) (P : Matrix (Line m) (Line m) K) (g : Gauge K) :
    Reads g (getRows (label G) (label G)) P (localM G P)
      (matCost (countLines G) (countLines G) 4) 0 := by
  rw [localM_eq]
  have hp : Reads g Code.arg P P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact matrix_meets (M := P.submatrix (label G) (label G)) (f := fun i j =>
    get .arg (label G i) (label G j)) (fun i j => get_meets (label G i) (label G j) hp)

def select (t : Book G) : Flow (PutMask.Map (Line m)) (PutMask.Map (Line m))
    (Finset (Line G.card)) :=
  (Flow.collectAll (fun i => .atIdx .arg (t.outer i))).map List.toFinset

theorem select_ok (G : Finset (Fin m)) (S : Finset (Line m)) (h : K → ℕ) :
    Holds (select (canonical G)) h (PutMask.bits S) (PutMask.bits S)
      (inside G S) (countLines G*4) 0 := by
  have hh : Meets ((Code.arg : Code (PutMask.Map (Line m)) _).run h (PutMask.bits S))
      (PutMask.bits S) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := (collectAll_spec (S := inside G S) (fun i =>
    (PutMask.read_ok hh (label G i)).iff (in_inside ..).symm)).map List.toFinset
  rw [orderedPart_finset] at ht
  exact ht

end Rank2.Large.CompactIndex
