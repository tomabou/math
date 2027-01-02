import NR15.SweepScan.Land

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

def total (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (a : Desk F) (c : Window) :=
  if c.1 < passes x then
    3 * (credit x h σ a +
      (passes x - (c.1+1))*(widthLeft (keep x σ) x.1.1 0 + 1) +
      (widthLeft (keep x σ) x.1.1 (here c) + 1)) + idle x σ a c
  else 0

namespace At
variable (p : At seed x h σ a c)
include p

theorem progress (b : here c < x.1.1) :
    1 + tax x h σ a (here c) +
        total x h σ (spent x c.1 (here c) a) (land x σ a c) ≤ total x h σ a c := by
  have l := p.advance b
  have t := spend b a h c.1 σ
  have m := width_mono (keep x σ) x.1.1 l.2.1.le
  have w := idle_le x σ (spent x c.1 (here c) a) (land x σ a c)
  rw [total,total,ite_eq_left p.running,ite_eq_left l.1.running,lands]
  by_cases j : keep x σ (here c) = true
  · have y := width_strict b j l.2.1
    omega
  have y : keep x σ (here c) = false := Bool.eq_false_iff.mpr j
  cases u : eligible x a (here c) with
  | true =>
    have y : 0 < tax x h σ a (here c) := by simp [tax,u,amount]
    omega
  | false =>
    have q := l.2.2 y u
    have a₀ : idle x σ a c = 1 := ite_eq_left ⟨b,y,u⟩
    omega

theorem complete : 1 + total x h σ a (again x c) ≤ total x h σ a c := by
  have l := p.running
  rw [total,total,ite_eq_left p.running,again]
  split
  next u =>
    have y := idle_le x σ a (c.1+1,0,c.2.2)
    have f := width_mono (keep x σ) x.1.1 (Nat.zero_le (c.2.2 0))
    have k := show passes x - (c.1+1) = passes x - (c.1+1+1) + 1 by omega
    rw [k,Nat.succ_mul (passes x - (c.1+1+1))]
    simp only [here]
    omega
  simp only [endAt,lt_self_iff_false,ite_false]
  omega

end At


end NR15.Rake
