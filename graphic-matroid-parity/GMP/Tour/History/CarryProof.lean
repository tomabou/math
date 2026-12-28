import GMP.Tour.History.Carry
import GMP.Tour.History.Credit

/-!
# Joining two completed sibling intervals

The left child was already stored on an earlier date. The right child
is the last slot appended at this date. Every join reads two different
owned slots.
-/

namespace GMP.Tour.History

open GMP.Cost

variable {L Q bits t i : ℕ} {r : Times} {a : Store}

theorem Partial.carry (h : Partial L Q bits r t i a) (hi : i < bits)
    (small : L ≤ 2^bits) (fit : (t+1)*Q ≤ 2^bits) (hit : 2^(i+1) ∣ t+1) :
    let z := join a (slot bits (t+1-2^i) i) (slot bits (t+1) i) L bits
    Interval L Q r (t+1) (i+1) z.1 ∧ z.2 ≤ 80+84*bits+2^(i+1)*rate bits Q := by
  have le := Nat.le_of_dvd (Nat.zero_lt_succ t) hit
  have low : 2^i ∣ t+1 := (pow_dvd_pow 2 (Nat.le_succ i)).trans hit
  have pos : 0 < 2^i := by positivity
  have twice : 2^(i+1) = 2^i+2^i := by rw [pow_succ,Nat.mul_two]
  rw [twice] at le
  have early : 0 < t+1-2^i := by omega
  have past : t+1-2^i ≤ t := by omega
  have older := slot_lt early past hi.le
  have newer : slot bits (t+1) i = t*(bits+1)+i := rfl
  have left : slot bits (t+1-2^i) i < a.size := by rw [h.size]; omega
  have right : slot bits (t+1) i < a.size := by rw [h.size,newer]; omega
  have ne : slot bits (t+1-2^i) i ≠ slot bits (t+1) i := by rw [newer]; omega
  obtain ⟨l,u⟩ := h.done _ early past i hi.le (Nat.dvd_sub low (dvd_refl _))
  obtain ⟨s,v⟩ := h.row _ le_rfl low
  have short : 2^i*Q ≤ 2^bits := (Nat.mul_le_mul_right Q (show 2^i ≤ t+1 by omega)).trans fit
  obtain ⟨m,sz,c⟩ := join_spec left right ne l s (u.trans short) (v.trans short) small
  have max := Nat.add_le_add u v
  rw [← Nat.add_mul,← twice] at max
  rw [Nat.sub_sub,← twice] at m
  exact ⟨⟨m,sz.trans_le max⟩,joined_price max c⟩

theorem Partial.ask (h : Partial L Q bits r t i a) (hi : i < bits)
    (small : L ≤ 2^bits) (fit : (t+1)*Q ≤ 2^bits) :
    let p := (decide (2^i*2 ∣ t+1),2^i*2,slot bits (t+1-2^i) i,slot bits (t+1) i)
    let z := construct a L bits p
    (2^(i+1) ∣ t+1 → Interval L Q r (t+1) (i+1) z.1) ∧
    z.2 ≤ 81+84*bits+(if 2^(i+1) ∣ t+1 then 2^(i+1) else 0)*rate bits Q := by
  by_cases hit : 2^(i+1) ∣ t+1
  · obtain ⟨m,c⟩ := h.carry hi small fit hit
    have use : 2^i*2 ∣ t+1 := by rwa [← pow_succ]
    simp only [construct,branch,ret,decide_eq_true use,ite_true,ite_eq_left hit]
    exact ⟨fun _ => m,by omega⟩
  have skip : ¬ 2^i*2 ∣ t+1 := by rwa [← pow_succ]
  simp only [construct,branch,ret,decide_eq_false skip,Bool.false_eq_true,ite_false,
    ite_eq_right hit,Nat.zero_mul]
  exact ⟨fun eq => (hit eq).elim,by change 9 ≤ _; omega⟩

theorem Partial.advance (h : Partial L Q bits r t i a) (hi : i < bits)
    (small : L ≤ 2^bits) (fit : (t+1)*Q ≤ 2^bits) :
    let z := step (L,bits,t+1) i (2^i,a)
    z.1.1 = 2^(i+1) ∧ Partial L Q bits r t (i+1) z.1.2 ∧
      z.2+2 + (t+1)%2^(i+1)*rate bits Q ≤ account bits Q + t%2^(i+1)*rate bits Q := by
  have work := h.ask hi small fit
  rw [step_eq]
  exact ⟨(pow_succ 2 i).symm,h.next _ work.1,
    pay _ _ _ _ _ (by have := work.2; dsimp only; omega)⟩

end GMP.Tour.History
