import GMP.Capped.Split
import GMP.Outer.Ledger

/-!
# The two pieces of the ledger come from one replay
-/

namespace GMP.Capped

open GMP.Driver Finset UMP GMP.Time

variable {n m c work bill i : ℕ} {C : ℝ}
    {G : Instance (Fin n) (Fin m)} {s : Selection m} {z : Report m}

theorem schedule (history : Replay G.matrix (Policy.K n) (cap n) s z)
    (hx : (i : ℝ) ≤ Real.sqrt n) :
    Restart.Schedule (Policy.factor n i) (limit n i) (history.trace.tables i) :=
  Replay.schedule (K := Policy.factor n) (cap := limit n) history hx

theorem measured (h : Outer.Priced n m c C z.events work)
    (history : Replay G.matrix (Policy.K n) (cap n) s z)
    (hn : 0 < n) (last : (bill : ℝ) ≤ C * Time.search n m n) :
    ∃ p : Prices history.trace m c C, p.measured = work + bill := by
  obtain ⟨steps,total,cost⟩ := h
  have bounds (i : ℕ) (hi : 0 < i) :
      (steps i : ℝ) ≤ C * (history.trace.tables i).length * Outer.rate n m c i := cost i hi
  refine ⟨⟨⟨other n steps,bill,?_,?_,?_,?_,?_,last⟩,steps,?_⟩,?_⟩
  · intro i hi h1
    have hx : (i : ℝ) ≤ Real.sqrt n := by
      rw [← scale_sqrt]
      exact h1.trans (scale_mono hn (by norm_num))
    have sched := schedule history hx
    obtain ⟨hk,hb⟩ := Capped.h1 hn h1
    have no : ¬ third n i := by
      intro h
      exact (h1.trans (scale_mono hn (by norm_num))).not_gt ((third_iff hn).mp h).1
    rw [hk,hb] at sched
    simp only [away,other,ite_eq_right no]
    exact ⟨sched,by rw [← Outer.rate_h h1]; exact bounds i hi⟩
  · intro i hi h1 h2
    have hx : (i : ℝ) ≤ Real.sqrt n := by
      rw [← scale_sqrt]
      exact h2.trans (scale_mono hn (by norm_num))
    have sched := schedule history hx
    obtain ⟨hk,hb⟩ := Capped.j2 hn hi h1 h2
    have no : ¬ third n i := fun h => h2.not_gt ((third_iff hn).mp h).1
    rw [hk,hb] at sched
    simp only [away,other,ite_eq_right no]
    exact ⟨sched,by rw [← Outer.rate_j2 h1 h2]; exact bounds i hi⟩
  · intro i hi h2 h3
    have yes := (third_iff hn).mpr ⟨h2,h3⟩
    simp only [away,other,ite_eq_left yes]
    exact ⟨.nil,by simp⟩
  · intro i hi h3 h4
    have sched := schedule history h4
    obtain ⟨hk,hb⟩ := Capped.near hn hi h3 h4
    have no : ¬ third n i := fun h => h3.not_ge ((third_iff hn).mp h).2
    rw [hk,hb] at sched
    simp only [away,other,ite_eq_right no]
    exact ⟨sched,by rw [← Outer.rate_near hn h3 h4]; exact bounds i hi⟩
  · intro i hi h4
    have no : ¬ third n i := by
      intro h
      apply h4.not_ge
      rw [← scale_sqrt]
      exact ((third_iff hn).mp h).2.trans (scale_mono hn (by norm_num [Time.cutoff]))
    simp only [away,other,ite_eq_right no,Trace.wins]
    change (steps i : ℝ) ≤ C * history.trace.wins i * Time.search n m i
    rw [← Outer.rate_long (c := c) hn h4,← history.long_single h4]
    exact bounds i hi
  · intro i hi
    have hp := (mem_Icc.mp (mem_filter.mp hi).1).1
    obtain ⟨h2,h3⟩ := (third_iff hn).mp (mem_filter.mp hi).2
    have hx : (i : ℝ) ≤ Real.sqrt n := by
      rw [← scale_sqrt]
      exact h3.trans (scale_mono hn (by norm_num [Time.cutoff]))
    have sched := schedule history hx
    obtain ⟨hk,hb⟩ := Capped.j3 hn hp h2 h3
    rw [hk,hb] at sched
    exact ⟨sched,by rw [← Outer.rate_j3 hn h2 h3]; exact bounds i hp⟩
  · simp only [Prices.measured,Time.Contracts.measured,total]
    rw [Nat.add_right_comm,split_sum]

end GMP.Capped
