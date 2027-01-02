import NR15.Root.HiSparsePay
import NR15.Press.Rank

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Branched NR53.Branched.Restart NR53.Phys NR53.Front
open NR15.Flag NR15.Flag.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
   {T : I → Digit.Stage F} {X : I → Digit.Frame F} {U : I → Ordinary.Answer}
   {M P R Q : I → ℕ} {W : I → Grid F} {A : I → Branched.Sheet F}
   {B : I → ℝ} {v : Branched.Sheet F} {m k n b d : ℕ}

theorem room_bound (q : Press.Setup δ v m k n b d) :
    (((v.1.1.1.1.1.2+1:ℕ):ℝ) * ((v.1.1.1.1.1.1+1:ℕ):ℝ)) ≤ Press.bill δ m k n := by
  have a := q.allowance
  have z := q.size
  have r : v.1.1.1.1.1.2+1 ≤ m*m := by omega
  have s : v.1.1.1.1.1.1+1 ≤ n := by omega
  have t : 1 ≤ (1000 * (logFactor n + 1:ℝ)) := by
    linarith only [Nat.cast_nonneg (α:=ℝ) (logFactor n)]
  have w : (m:ℝ)*m*n ≤ Press.bill δ m k n :=
    (le_mul_of_one_le_left (by positivity) t).trans q.room.block
  exact le_trans (by exact_mod_cast Nat.mul_le_mul r s) w

theorem time_bound (q : Press.Setup δ v m k n b d) :
    ((v.1.1.1.1.1.1:ℝ)*logFactor (Restart.ceiling v)) ≤ Press.bill δ m k n := by
  have z := q.size
  have t : v.1.1.1.1.1.1 ≤ n := by omega
  have y := q.piles
  have w : 1 ≤ (m:ℝ)*m :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr q.room.pos) (Nat.one_le_cast.mpr q.room.pos)
  have u : (n:ℝ) ≤ (m:ℝ)*m*n := le_mul_of_one_le_left (by positivity) w
  have r := Nat.cast_le (α:=ℝ) |>.mpr y
  push_cast at r
  apply le_trans _ q.room.block
  rw [mul_comm]
  exact mul_le_mul (by linarith only [r,Nat.cast_nonneg (α:=ℝ) (logFactor n)])
    ((Nat.cast_le.mpr t).trans u) (by positivity) (by positivity)

set_option maxHeartbeats 1200000 in
theorem provision (q : ∀ i, Press.Ready δ (T i) (X i) (U i) (M i) (Q i) (P i) (R i)) :
    Supply (fun i => Press.bill δ (M i) (Q i) (P i))
      (fun i => Digit.width (X i)) (fun i => Digit.height (X i))
      (fun i => (Restart.press (page (T i) (X i) (U i))).2)
      (fun i => (Restart.limited (page (T i) (X i) (U i))).1.2)
      (fun i => Restart.ceiling (page (T i) (X i) (U i))) := by
  choose b z using fun i => (q i).setup
  refine ⟨⟨fun i => room_bound (z i),?_⟩,fun i => time_bound (z i),?_⟩
  · intro i
    exact (Nat.cast_le.mpr ((direct_size (board (X i)) (X i).1.2.2.1.2.1).trans (z i).records)).trans (z i).room.line
  intro i k e
  exact logFactor_mono (given_bound (q i).allowed.supported.runs k e)

theorem pay_data (p : 0 < δ)
    (q : ∀ i, Press.Ready δ (T i) (X i) (U i) (M i) (Q i) (P i) (R i)) :
    Paid F (fun i => input (T i) (X i) (U i))
      (fun i => let v := page (T i) (X i) (U i)
                ((limited v).1,(sparseInput v).2,(Restart.press v).2))
      (fun i => Press.bill δ (M i) (Q i) (P i)) := by
  choose b z using fun i => (q i).grant
  have t := Press.pay_page q
  have g := Restart.control_input (fun i => page (T i) (X i) (U i)) (fun i => (z i).old.runs)
  exact t.fst.pair ((t.seq (g.mono (fun i => (z i).openTime))).snd.pair
    ((t.seq (Press.exchange p z)).fst.snd))

end Logbook
end NR15.Root.High
