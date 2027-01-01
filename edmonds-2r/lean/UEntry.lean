import UInput
import UGrid
import USim

/-!
# Three entry points

All three share the same solver. With no grid, simulate each gate of
the working-field job over the original field. This simulation uses a
coefficient bound determined by the dimensions alone.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform
open Edmonds

namespace Job

def supplied (m n p : ℕ) : Job (Answer m n p) :=
  solve (fun i => address (I := ExtendedCells m n p) (.inl i))
    (fun j => address (I := ExtendedCells m n p) (.inr j))

def rational (m n p : ℕ) : Job (Answer m n p) := do
  let G ← rationalGrid (gridSize m)
  solve address G

def auxiliary (m n p : ℕ) : Job (Answer m n p) := do
  let G ← powerGrid (gridSize m) (.cell (nCells m n p))
  solve address G

def arbitrary (m n p : ℕ) : Job (Answer m n p) :=
  runAux (degreeBound (size m n p)) (nCells m n p) (auxiliary m n p)

end Job

private theorem ops_bound (b : ℕ) (pos : 1 ≤ b) :
    auxFee b + 100 + 1 ≤ 10^8 * (2*b)^3 := by
  have hb : b+1 ≤ 2*b := by omega
  have h := Nat.pow_le_pow_left hb 3
  have u : 1 ≤ (b+1)^3 := Nat.pow_pos (Nat.succ_pos _)
  unfold auxFee
  omega

private theorem combine {u v a b : ℕ} (h : u ≤ v) (k : a+1 ≤ b) : u + v*a ≤ v*b := by
  apply le_trans _ (Nat.mul_le_mul_left _ k)
  rw [Nat.mul_succ, add_comm]
  exact Nat.add_le_add_left h _

/-- Each inspected entry uses the scalar solver on m blocks. The first
term covers the common work, grid generation and certificate writes. -/
def fastBound (m n p : ℕ) :=
  10^29 * ((size m n p + 1)^4 + n*p*(min n p+1)*(m+1)^11)

/-- In the simulation, each working-field operation costs at most a
cubic polynomial in the degree bound of order (size + 1)^47. -/
def generalBound (m n p : ℕ) :=
  10^230 * ((size m n p + 1)^4 + n*p*(min n p+1)*(m+1)^11) * (size m n p+1)^141

private theorem shape_le (m n p : ℕ) :
    (size m n p + 1)^4 + n*p*(min n p+1)*(m+1)^11 ≤ 2 * (size m n p+1)^14 := by
  let t := size m n p+1
  have hm : m+1 ≤ t := by unfold t size; omega
  have hn : n ≤ t := by unfold t size; omega
  have hp : p ≤ t := by unfold t size; omega
  have hmin : min n p+1 ≤ t := by unfold t size; omega
  have h4 : t^4 ≤ t^14 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
  calc
    _ ≤ t^14 + t*t*t*t^11 := Nat.add_le_add h4 (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hn hp) hmin) (Nat.pow_le_pow_left hm 11))
    _ = 2 * t^14 := by
      rw [show t*t*t = t^3 from by rw [pow_succ, sq],← pow_add,two_mul]

theorem fastBound_le (m n p : ℕ) : fastBound m n p ≤ (2 * 10^29) * (size m n p+1)^14 := by
  apply le_trans (Nat.mul_le_mul_left _ (shape_le m n p))
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

theorem generalBound_le (m n p : ℕ) : generalBound m n p ≤ (2 * 10^230) * (size m n p+1)^155 := by
  let t := size m n p+1
  calc
    _ ≤ 10^230 * (2 * t^14) * t^141 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (shape_le m n p))
    _ = (2 * 10^230) * t^155 := by
      rw [← Nat.mul_assoc, Nat.mul_assoc (10^230 * 2), ← Nat.pow_add, Nat.mul_comm (10^230) 2]

theorem fast_ok (m n p : ℕ) :
    gridSize m * 100 + 10 + solveFee m n p ≤ fastBound m n p := by
  let N := size m n p
  have hm : m ≤ N := by unfold N size; omega
  have hp : p ≤ N := by unfold N size; omega
  have overhead : gridSize m * 100 + 10 + outFee m p ≤ 10^5 * (N+1)^4 := by
    apply le_trans (b := 256*(N+1)^3*100+10+outFee N N)
    · exact Nat.add_le_add
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (gridSize_bound hm)) _)
        (by unfold outFee; omega)
    · unfold outFee
      ring_nf
      omega
  unfold solveFee fastBound
  rw [Nat.add_comm (workFee ..),← Nat.add_assoc]
  apply le_trans (Nat.add_le_add overhead (workFee_bound m n p))
  rw [Nat.mul_add (10^29), Nat.mul_add (10^28)]
  unfold N
  omega

private theorem absorb (m n p : ℕ) : 100*(nCells m n p+1) ≤ fastBound m n p := by
  apply le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (nCells_le m n p) 1))
  unfold fastBound
  rw [Nat.mul_add (10^29)]
  apply le_trans _ (Nat.le_add_right _ _)
  ring_nf
  omega

private theorem pow (u t : ℕ) :
    10^29 * u * (10^8 * (2*(10^64 * t^47))^3) ≤ 10^230 * u * t^141 := by
  calc
    _ = (8 * 10^229) * u * t^141 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

theorem general_ok (m n p : ℕ) :
    100*(nCells m n p+1) + fastBound m n p * (auxFee (degreeBound (size m n p))+100) ≤
      generalBound m n p := by
  let N := size m n p
  let b := degreeBound N
  have pos : 1 ≤ b := Nat.mul_pos (by decide) (Nat.pow_pos (Nat.succ_pos _))
  exact (combine (absorb m n p) (ops_bound b pos)).trans (pow _ (N+1))

end SymbolicRank.Uniform
