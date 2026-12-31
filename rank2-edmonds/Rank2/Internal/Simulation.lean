import Rank2.Internal.Finite
import Rank2.Internal.Counters

/-! Arithmetic is three table reads and one literal address.
The simulation preserves branches and peak height is zero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Finite
open Run Code

variable {A B : Wire} {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L] [Fintype L]

omit [DecidableEq K] [Fintype L] in
theorem low_bank (L : Type) [Field L] [DecidableEq L] (g : Gauge K) :
    Low g 0 (Bank L) (bank L K) :=
  ⟨fun _ => trivial,fun _ _ _ => trivial⟩

set_option maxHeartbeats 800000 in
theorem compile_ok (g : Gauge K) (p : Code A B) (x : A L) :
    Cost g (compile L p) (bank L K, put K A x) (put K B (p.run (height none) x).val)
      (4*(p.run (height none) x).work) 0 := by
  induction p with
  | arg => exact Cost.snd _ (low g _ x)
  | fst => exact (Cost.snd _ (low g _ x)).left
  | snd => exact (Cost.snd _ (low g _ x)).right
  | seq p q hp hq =>
    have h := (Cost.fst (low_bank L g) _).pair (hp x)
    rw [compile,Code.run,bind_work,Nat.mul_add,bind_val]
    simpa only [Nat.zero_add,max_self] using h.seq (hq (p.run (height none) x).val)
  | keep p q hp hq =>
    have h := (Cost.fst (low_bank L g) _).pair ((Cost.snd _ (low g _ x)).pair (hp x))
    rw [compile,Code.run,bind_work,Nat.mul_add,bind_val]
    simpa only [Nat.zero_add,max_self] using h.seq (hq (x,(p.run (height none) x).val))
  | pair p q hp hq =>
    rw [compile,Code.run]
    simp only [bind_val,bind_work,Run.pure,add_zero,Nat.mul_add]
    exact (hp x).pair (hq x)
  | lit b => exact (Cost.addr ..).weaken (by simp [Code.run,step]) le_rfl
  | op o p q hp hq =>
    have h := ((Cost.fst (low_bank L g) _).right.get (key o)).read (hp x)
    have t := h.read (hq x)
    rw [compile,Code.run]
    simp only [bind_val,bind_work,Run.step]
    simp only [bank,lookup,put] at t
    exact t.weaken (by cases o <;> simp only [Arith.cost] <;> omega) le_rfl
  | isZero p hp =>
    exact ((Cost.fst (low_bank L g) _).left.read (hp x)).weaken
      (by simp only [Code.run,bind_work,step]; omega) le_rfl
  | flag b => exact (Cost.flag ..).weaken (by simp [Code.run,step]) le_rfl
  | cond t p q ht hp hq =>
    rw [compile,Code.run]
    simp only [bind_val,bind_work,step]
    rcases h : (t.run (height none) x).val with _|_
    · have hc := ht x
      rw [h] at hc
      exact (hc.cond (hq x)).weaken (by simp; omega) le_rfl
    · have hc := ht x
      rw [h] at hc
      exact (hc.cond (hp x)).weaken (by simp; omega) le_rfl
  | number n => exact (Cost.number ..).weaken (by simp [Code.run,step]) le_rfl
  | plus p q hp hq =>
    exact ((hp x).plus (hq x)).weaken (by simp only [Code.run,bind_work,step]; omega) le_rfl
  | minus p q hp hq =>
    exact ((hp x).minus (hq x)).weaken (by simp only [Code.run,bind_work,step]; omega) le_rfl
  | le p q hp hq =>
    exact (((hp x).le (hq x)).flag _ decide_eq_true_iff).weaken
      (by simp only [Code.run,bind_work,step]; omega) le_rfl
  | addr n => exact (Cost.addr ..).weaken (by simp [Code.run,step]) le_rfl
  | toNat p hp =>
    exact (hp x).index.weaken (by simp only [Code.run,bind_work,step]; omega) le_rfl
  | bounded p z hp =>
    have h := hp x
    refine ⟨?_,trivial⟩
    simpa only [Meets,compile,Code.run,bind_val,bind_work,bind_peak,step,put,h.run.1,
      Nat.max_zero,true_and] using And.intro
        (show ((compile L p).run (height g) (bank L K, put K _ x)).work + 2 ≤
          4*((p.run (height none) x).work + 2) by have := h.run.2.1; omega) h.run.2.2
  | read v i hv hi =>
    exact ((hv x).read (hi x)).weaken (by simp only [Code.run,bind_work,step]; omega) le_rfl
  | write v i y hv hi hy =>
    rw [compile,Code.run]
    simp only [bind_val,bind_work,step,put_set]
    exact ((hv x).set (hi x) (hy x)).weaken (by omega) le_rfl
  | tab f hf =>
    refine ⟨?_,low ..⟩
    rw [compile,Code.run,Code.run]
    refine ⟨funext fun i => (hf i x).run.1,?_,Finset.sup_le fun i _ => (hf i x).run.2.2⟩
    simp only [Run.tab,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have := (hf i x).run.2.1
    omega

end Rank2.Internal.Finite
