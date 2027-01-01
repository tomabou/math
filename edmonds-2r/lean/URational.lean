import UEntry
import URatTrace
import InputFields

/-!
# One executable program for every rational input length

The grid and the bit estimate never enter the program as advice.
The first is computed by addition. The second is used only in proofs.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform
open Edmonds
variable {m n p N : ℕ}

theorem rational_height (h : m ≤ N) (B : ℕ) :
    workHeight N B (gridSize m) ≤ (B+1) * degreeBound N := by
  have g := gridSize_bound h
  have pos : 1 ≤ (N+1)^3 := Nat.pow_pos (Nat.succ_pos _)
  have h1 : B + gridSize m + 1 ≤ (B+1) * (257 * (N+1)^3) := by
    calc
      _ ≤ (B+1) * (gridSize m + 1) := by ring_nf; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  apply (workHeight_bound ..).trans
  apply (Nat.mul_le_mul_left _ h1).trans
  unfold degreeBound
  generalize N+1 = t
  calc
    _ = (B+1) * (257 * 10^60 * t^47) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

theorem limit_lower (u : Input m n p ℚ) :
    u.bits ≤ u.limit ∧ gridSize m ≤ u.limit := by
  have h := degreeBound_ok (m := m) (N := size m n p) (by unfold size; omega)
  unfold Input.limit
  exact ⟨(Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega)),
    (show gridSize m ≤ degreeBound (size m n p) by omega).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩

theorem input_bits (u : Input m n p ℚ) : (Tape.init u.data).HtBound u.limit :=
  Tape.init_all u.data (P := fun x => ht x ≤ u.limit)
    (fun i => (u.bounded i).trans (limit_lower u).1)

theorem Checks.rational (u : Input m n p ℚ) (r : u.rankTwo) :
    Checks (Tape.init u.data) (Job.rational m n p) (fastBound m n p) u.limit
      (fun _ c => c.Valid u.A u.B rationalPoint) := by
  unfold Job.rational
  refine (rationalGrid (Tape.init u.data) (gridSize m)).bind'
    (d := solveFee m n p) (fast_ok m n p) (limit_lower u).2 ?_
  intro t st G hg
  have hd := (Tape.init_vec u.data u.bounded).use st
  exact (solve hd r hg (integer_injective _)).mono le_rfl
    (rational_height (by unfold size; omega) _)

def RatSizes {α : Type} (code : Job α) (s : Tape ℚ) (D : ℕ) : Prop :=
  code.BitSafe s D ∧
    ∀ i : Fin (code.run s).tape.data.size,
      ratBinarySize (code.run s).tape.data[i.val] ≤ 2*D+3

theorem Checks.ratSizes {α : Type} {code : Job α} {s : Tape ℚ} {c D : ℕ}
    {P : Tape ℚ → α → Prop}
    (a : Checks s code c D P) (h : s.HtBound D) : RatSizes code s D :=
  ⟨Job.bits code s h a.safe a.peak,Job.final_bits code s h a.peak⟩

end SymbolicRank.Uniform
