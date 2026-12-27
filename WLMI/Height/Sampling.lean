import WLMI.Height.Dense
import WLMI.Height.Ticket
import WLMI.Pairs.Radix

/-!
# Common denominators of all specializations

Every bound in this file applies to the entire alphabet and all of its
binary subset sums. No distinctness assumption is made.
-/
noncomputable section
namespace WLMI.Height
open Finset Function Matrix WLMI.Flag

variable {K : Type} [Field K] {g : Gauge K} {b l m : ℕ} {x d : K}

theorem Gauge.power (h : g.short b x) (j : ℕ) :
    g.short (j*(b+g.loss)) (x^j) := by
  induction j with
  | zero => rw [pow_zero,zero_mul]; exact g.one
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul,← Nat.add_assoc]
    exact g.times ih h

/-- Clear all powers with a fixed power of d. -/
theorem Letters.powers (l : ℕ) (hd : d ≠ 0) (hs : g.short b d) (hx : g.short b (d*x)) :
    Letters g (fun i : Fin l => x^i.val) (l*(b+g.loss)+g.loss) := by
  refine ⟨d^l,pow_ne_zero _ hd,g.mono (Nat.le_add_right _ _) (Gauge.power hs l),?_⟩
  intro i
  have hi := g.times (Gauge.power hs (l-i.val)) (Gauge.power hx i.val)
  rw [← Nat.add_mul,Nat.sub_add_cancel i.isLt.le,mul_pow,← mul_assoc,← pow_add,
    Nat.sub_add_cancel i.isLt.le] at hi
  exact hi

theorem Letters.mask {s : Fin m → K} (h : Letters g s b) (w : Fin m → Bool) :
    ∃ t : K, t ≠ 0 ∧ g.short (b+m) t ∧
      g.short (b+m) (t * ∑ i, if w i then s i else 0) := by
  obtain ⟨d,hd,hs,hv⟩ := h
  refine ⟨d,hd,g.mono (Nat.le_add_right _ _) hs,?_⟩
  rw [mul_sum]
  have h' (i : Fin m) : g.short b (d * (if w i then s i else 0)) := by
    split
    · exact hv _
    · rw [mul_zero]; exact g.zero _
  simpa only [card_univ,Fintype.card_fin] using
    g.sum_bound univ (fun i _ => h' i)

theorem Letters.all {s : Alphabet K l} (h : Letters g s b) :
    Letters g (letter s) (b+l) := by
  obtain ⟨d,hd,hs,hv⟩ := h
  refine ⟨d,hd,g.mono (Nat.le_add_right _ _) hs,fun v => ?_⟩
  rw [letter,sumRange_eq,mul_sum]
  have h' (i : Fin l) : g.short b (d * (if v i then s i else 0)) := by
    split
    · exact hv _
    · rw [mul_zero]; exact g.zero _
  simpa only [card_univ,Fintype.card_fin] using
    g.sum_bound univ (fun i _ => h' i)

/-- The first method in characteristic zero. -/
theorem Letters.radix (l : ℕ) : Letters rational (letter (Flag.radix ℚ l)) l := by
  refine ⟨1,one_ne_zero,rational.mono (Nat.zero_le l) rational.one,fun v => ?_⟩
  rw [one_mul,radix_read]
  refine ⟨(numeral v : ℤ),?_,by simp⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (numeral_lt v).le

/-- The second method includes all failures, even a zero subset sum. -/
theorem Letters.subsetPowers {s : Fin m → K} (h : Letters g s b) (w : Fin m → Bool) (l : ℕ) :
    Letters g (letter (fun i : Fin l => (∑ j, if w j then s j else 0)^i.val))
      (l*(b+m+g.loss)+g.loss+l) := by
  obtain ⟨d,hd,hs,hx⟩ := h.mask w
  exact (Letters.powers l hd hs hx).all

/-- Binary subset sums of the power basis. The coarse shift bound suffices
even when the size of the alphabet is not restricted by the degree. -/
theorem Letters.rootPowers {n H : ℕ} {θ : K} {c : Fin (n+1) → ℤ}
    (hc : ∀ i, |c i| ≤ 2^H) (he : θ^(n+1) = value θ c) (l : ℕ) :
    Letters (powerGauge hc he) (letter fun i : Fin l => θ^i.val) (l*(H+1)+l) := by
  let g := powerGauge hc he
  have ht : Coords n θ 0 1 := g.one
  apply Letters.all
  refine ⟨1,one_ne_zero,g.mono (Nat.zero_le _) g.one,fun i => ?_⟩
  exact (ht.shifts hc he i.val).mono (by
    rw [zero_add]; exact Nat.mul_le_mul_right _ i.isLt.le)

end WLMI.Height
end
