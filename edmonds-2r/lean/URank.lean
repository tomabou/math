import URankPass
import URankRun

/-! # A uniform rank-improvement controller

The controller starts at zero, shares the factorization across all
passes, and adds the first successful displacement. It allocates
N+1 passes. At a recursive call the number of consumed passes is at
most the current rank, so the empty-fuel branch is unreachable.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform
variable {I J K F : Type} [Ix I] [Ix J] [Ix K] [DecidableEq J] [DecidableEq K]

namespace Job

def runRank (A : Matrix J K Slot) (B : I → Matrix J K Slot) (w : UpdateSlots I J K)
    (solver : ScalarJob I) : ℕ → (I → Slot) → Job (RankAnswer I J K)
  | 0, x => pure ⟨0,Fin.elim0,Fin.elim0,x⟩
  | k+1, x => do
    let _ ← visit
    let ans ← rankPass A B w x solver
    match ans with
    | .inl cert => return cert
    | .inr z =>
      let next ← vadd x z
      runRank A B w solver k next

def rankLoop (N : ℕ) (A : Matrix J K Slot) (B : I → Matrix J K Slot)
    (solver : ScalarJob I) : Job (RankAnswer I J K) := do
  let w ← factor B
  runRank A B w solver (N+1) (fun _ => 0)

end Job

namespace Checks
open RankLoop

variable [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    [Field F] [Height F] [DecidableEq F] [Infinite F]
    {s : Tape F} {N L Y S H : ℕ} {solver : ScalarJob I}
    {A : Matrix J K Slot} {B : I → Matrix J K Slot}
    {M : Matrix J K F} {P : I → Matrix J K F}
    {x : I → Slot} {v : I → F} {w : UpdateSlots I J K} {u : MatUpdate I J K F}

/-- The remaining passes are bounded by one plus the gap from the
current numerical rank to the smaller matrix dimension. The controller
can have extra fuel, but only actual rank increases consume passes. -/
theorem runRank (fuel spent : ℕ) (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (hs : s.Upd w u (hFactor N L)) (fac : Factors u (fun i => Matrix.toLin' (P i)))
    (hx : s.Vec x v (pointHt spent Y)) (steps : spent + fuel = N + 1)
    (reached : spent ≤ (value M P v).rank)
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (solve : ScalarChecks s solver (entryHt N L Y) Y S H) :
    Checks s (Job.runRank A B w solver fuel x)
      ((min (card J) (card K) - (value M P v).rank + 1) *
        Raise.roundFee N (card J) (card K) S) (hRank N L Y H)
      (RankPost M P (pointHt N Y)) := by
  induction fuel generalizing s spent x v with
  | zero =>
    have := Matrix.rank_le_card_width (value M P v)
    omega
  | succ k ih =>
    have wire := hx.mono (point_mono Y (show spent ≤ N by omega))
    let rem := min (card J) (card K) - (value M P v).rank
    let fee := Raise.roundFee N (card J) (card K) S
    rw [Job.runRank,Nat.succ_mul]
    refine (visit s _).bind' (d := Raise.passFee N (card J) (card K) S +
      (Raise.addFee N + rem * fee)) (by unfold rem fee Raise.roundFee; omega) le_rfl ?_
    intro t st _ _
    refine (rankPass (a.use st) (fun i => (b i).use st) (hs.use st) fac (wire.use st)
      hI hJ hK (solve.use st)).bind' (d := Raise.addFee N + rem * fee)
      le_rfl le_rfl ?_
    rintro q tq (cert|z) ans
    · exact .done ans
    obtain ⟨y,hy,better⟩ := ans
    have rank := Matrix.rank_le_card_width (value M P (v+y))
    have rows := Matrix.rank_le_card_height (value M P (v+y))
    have count : min (card J) (card K) - (value M P (v+y)).rank + 1 ≤ rem := by
      unfold rem
      omega
    have size : pointHt spent Y + Y + 1 ≤ hRank N L Y H := by
      rw [point_next]
      exact (point_mono Y (by omega)).trans (point_le N L Y H)
    have sq := st.trans tq
    refine (vadd (hx.use sq) hy).bind' (d := rem * fee)
      (Nat.add_le_add_right (Raise.add_cost hI) _) size ?_
    intro d qd next hn
    have sd := sq.trans qd
    rw [point_next] at hn
    exact (ih (spent+1) (a.use sd) (fun i => (b i).use sd) (hs.use sd) hn
      (by omega) (by omega) (solve.use sd)).mono (Nat.mul_le_mul_right _ count) le_rfl

/-- The returned point attains commutative rank, and the returned
pivot lists index a nonzero minor of precisely that order. -/
theorem rankLoop (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (r : ∀ i, (P i).rank ≤ 2) (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (solve : ScalarChecks s solver (entryHt N L Y) Y S H) :
    Checks s (Job.rankLoop N A B solver) (rankFee N (card J) (card K) S) (hRank N L Y H)
      (fun u ans => ∃ y, u.Vec ans.point y (pointHt N Y) ∧
        commRank (pencilMatrix M P) = ans.rank ∧ (value M P y).rank = ans.rank ∧
        ((value M P y).submatrix ans.rows ans.cols).det ≠ 0) := by
  unfold Job.rankLoop
  refine (factor b r hI hJ hK).bind' (Raise.total_cost hJ hK S) (factor_le N L Y H) ?_
  rintro t st w ⟨u,hs,fac⟩
  have zero : t.Vec (fun _ => 0) (0 : I → F) (pointHt 0 Y) := by
    simp only [pointHt,zero_mul,add_zero]
    exact fun _ => t.zero
  exact (runRank (N+1) 0 (a.use st) (fun i => (b i).use st) hs fac zero
    (Nat.zero_add _) (Nat.zero_le _) hI hJ hK (solve.use st)).mono
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sub_le _ _))) le_rfl

end Checks
end SymbolicRank.Uniform
