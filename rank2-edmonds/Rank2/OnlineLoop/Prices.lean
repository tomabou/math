import Rank2.OnlineLoop.Round
import Rank2.OnlineMeter.Count

/-! Compute the runtime integer fees once. A depth-bounded run may
charge one linear-times-logarithms setup per frame, and a single
square-times-logarithms reserve covers all these terms. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
namespace Rank2.OnlineLoop
open Online Forest Forest.Epoch Forest.Epoch.Loop UniformForest UniformForest.Interior
open OnlinePhase
variable {d m n p c t q v w b k : ℕ} {f : Rates} {T : Assets f d m p} {j : Design m n p}

open UniformDense (Post)

def scale (q : ℕ) := 16*(q+100201000)
def quota (q : ℕ) := 8*(q+100201000)+4098

def prices (q m : ℕ) : Run (ℕ × ℕ) :=
  let h := OnlineMeter.digits (m+1)
  let l := h.val+2
  let x := l*l
  let z := x*x
  .step (scale q*l,(100201000+q)*(m+1)*(z*x*l)) (h.work+128)

theorem reserve_eq (m : ℕ) : reserve m = ((m+1)*span m)*per m := by
  unfold reserve per
  ring

theorem reserve_per (m : ℕ) : per m ≤ reserve m := by
  rw [reserve_eq]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (span_pos m))

theorem reserve_one (m : ℕ) : m+1 ≤ reserve m := (per_pos m).trans (reserve_per m)

theorem prices_ok (q m : ℕ) :
    Post (prices q m) (144*reserve m) 0
      (fun a => a.1 = scale q*span m ∧ a.2 = unitPrice m (q*per m)) := by
  have h := OnlineMeter.digits_ok (m+1)
  refine ⟨?_,?_,le_rfl⟩
  · dsimp only [prices,Run.step]
    rw [h.val]
    unfold unitPrice per OnlinePhase.span limit
    constructor <;> ring
  · have hu := Nat.le_mul_of_pos_left (span m) (show 0 < m+1 by omega)
    have ht : span m ≤ reserve m :=
      hu.trans ((show (m+1)*span m ≤ per m by simpa using per_pow m (k:=1) (by decide)).trans (reserve_per m))
    have hr := reserve_one m
    have hw := h.work
    change (OnlineMeter.digits (m+1)).work+128 ≤ _
    unfold OnlinePhase.span at ht
    omega

theorem scale_ok (q m : ℕ) : q*span m ≤ scale q*span m ∧ 100000000 ≤ scale q*span m := by
  have h := Nat.le_mul_of_pos_right (scale q) (span_pos m)
  exact ⟨Nat.mul_le_mul_right _ (by unfold scale;omega),
    le_trans (by unfold scale;omega) h⟩

theorem run_paid {u : ℕ} (hu : u = unitPrice m (q*per m))
    (hk : k ≤ 8*((m+1)*span m)) :
    k*u+1+4096*per m+1 ≤ quota q*reserve m := by
  have hw : k*u ≤ 8*(q+100201000)*reserve m := by
    rw [hu]
    apply (Nat.mul_le_mul_right _ hk).trans
    rw [reserve_eq]
    unfold unitPrice
    exact le_of_eq (by ring)
  have hr := reserve_per m
  have hm := reserve_one m
  unfold quota
  rw [Nat.add_mul]
  omega

theorem scale_room (m q : ℕ) :
    quota q*reserve m + 5000*(m+1) + 144*reserve m + 1 ≤ scale q*reserve m := by
  have hs := reserve_one m
  have hx := Nat.zero_le (q*reserve m)
  unfold quota scale
  ring_nf at hx ⊢
  omega

end Rank2.OnlineLoop
