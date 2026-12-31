import Rank2.OnlineExtension.Tower

/-! The depth of the field tower is computed with two halving
loops. No cardinality of an extension is evaluated at runtime. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

def halves (d : ℕ) : Run ℕ :=
  if h : d < 2 then .step 0 8
  else
    let x := halves (d/2)
    ⟨x.val+1,x.work+16,x.peak⟩
termination_by d
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem halves_ok (d : ℕ) :
    Post (halves d) (16*limit d) 0 (fun n => n = Nat.log 2 d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [halves]
    split
    · next hd =>
      constructor <;> simp [Run.step,limit,Nat.log_of_lt hd]
    · next hd =>
      have h := ih (d/2) (Nat.div_lt_self (by omega) (by decide))
      constructor
      · dsimp only
        rw [h.val, Nat.log_of_one_lt_of_le (by decide : 1 < 2) (not_lt.mp hd)]
      · have hw := h.work
        unfold limit at *
        dsimp only
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) (not_lt.mp hd)]
        omega
      · exact h.peak

def depth (d : ℕ) : Run ℕ :=
  let x := halves d
  let y := halves (x.val+2)
  ⟨y.val+1,x.work+y.work+24,max x.peak y.peak⟩

theorem depth_ok (d : ℕ) :
    Post (depth d) (80*limit d) 0 (fun n => n = Nat.log 2 (limit d)+1) := by
  have h := halves_ok d
  have j := halves_ok (limit d)
  dsimp only [depth]
  rw [h.val]
  refine ⟨congrArg (·+1) j.val,?_,max_le h.peak j.peak⟩
  have hl : limit (limit d) ≤ limit d+2 :=
    Nat.add_le_add_right (Nat.log_le_self 2 (limit d)) 2
  have hb : 2 ≤ limit d := by unfold limit;omega
  change (halves d).work + (halves (limit d)).work + 24 ≤ _
  have hw := h.work
  have hj := j.work
  omega

theorem enough (d : ℕ) (hq : 2 ≤ q) : d ≤ q^(2^(depth d).val : ℕ) := by
  have h₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (limit d)
  rw [(depth_ok d).val]
  apply h₁.le.trans
  apply (Nat.pow_le_pow_left hq _).trans
  apply Nat.pow_le_pow_right (by omega)
  exact (show Nat.log 2 d + 1 ≤ limit d by unfold limit;omega).trans h₂.le

theorem tariff_growth (d : ℕ) :
    131072^(depth d).val ≤ 131072*limit d^17 := by
  rw [(depth_ok d).val,pow_succ']
  apply Nat.mul_le_mul_left
  have hp : limit d ≠ 0 := by unfold limit;omega
  have h := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hp) 17
  rw [←pow_mul,Nat.mul_comm,pow_mul] at h
  exact h

end Rank2.OnlineTower
