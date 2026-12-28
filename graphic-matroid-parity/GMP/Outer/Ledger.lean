import GMP.Outer.Rate

/-!
# Summing actual scalar prices over the replay

One ledger entry can collect a completed short layer, or one successful
long step. Its price is the measured number of scalar operations, including
control transfers. The equality in `Priced` ensures the subsequent finite
sum neither loses an operation nor includes an unperformed call.
-/

namespace GMP.Outer

open GMP.Driver Finset UMP

variable {n m c ℓ work bill : ℕ} {C : ℝ}
variable {es : List Log.Event} {xs : List Restart.Entry}

def Priced (n m c : ℕ) (C : ℝ) (events : List Log.Event) (price : ℕ) :=
  ∃ steps : ℕ → ℕ,
    price = ∑ i ∈ Icc 1 n, steps i ∧
    ∀ i : ℕ, 0 < i → (steps i : ℝ) ≤ C * (Log.entries events i).length * rate n m c i

theorem Priced.nil : Priced n m c C [] 0 := by
  refine ⟨fun _ => 0,by simp,?_⟩
  intro i _
  simp [Log.entries]

theorem Priced.cons (h : Priced n m c C es work)
    (pos : 0 < ℓ) (le : ℓ ≤ n)
    (bound : (bill : ℝ) ≤ C * xs.length * rate n m c ℓ) :
    Priced n m c C ((ℓ,xs) :: es) (bill + work) := by
  obtain ⟨steps,total,cost⟩ := h
  refine ⟨fun i => (if ℓ = i then bill else 0) + steps i,?_,?_⟩
  · have mem : ℓ ∈ Icc 1 n := mem_Icc.mpr ⟨pos,le⟩
    rw [sum_add_distrib,← total]
    simp [mem]
  intro i hi
  simp only [Log.entries]
  by_cases eq : ℓ = i
  · subst i
    simp only [ite_true,Nat.cast_add,List.length_append]
    linarith only [bound,cost ℓ hi]
  rw [ite_eq_right eq,ite_eq_right eq,zero_add]
  exact cost i hi

variable {G : Instance (Fin n) (Fin m)} {s : Selection m} {z : Report m}

/-- A pointwise price bound on actual events yields all five contracts,
including the restart schedules and the terminal singleton law. -/
theorem Priced.measured
    (h : Priced n m c C z.events work)
    (history : Replay G.matrix (Policy.K n) (Policy.cap n) s z)
    (hn : 0 < n) (last : (bill : ℝ) ≤ C * Time.search n m n) :
    ∃ t : Time.Contracts history.trace m c C, t.measured = work + bill := by
  obtain ⟨steps,total,cost⟩ := h
  have bounds (i : ℕ) (hi : 0 < i) :
      (steps i : ℝ) ≤ C * (history.trace.tables i).length * rate n m c i := cost i hi
  refine ⟨⟨steps,bill,?_,?_,?_,?_,?_,last⟩,?_⟩
  · intro i hi hi₁
    have hx : (i : ℝ) ≤ Real.sqrt n := by
      rw [← Time.scale_sqrt]
      exact hi₁.trans (Time.scale_mono hn (by norm_num))
    have schedule := history.policy_schedule hx
    obtain ⟨hk,hb⟩ := Policy.h1 hn hi₁
    rw [hk,hb] at schedule
    exact ⟨schedule,by rw [← rate_h hi₁]; exact bounds i hi⟩
  · intro i hi hi₁ hi₂
    have hx : (i : ℝ) ≤ Real.sqrt n := by
      rw [← Time.scale_sqrt]
      exact hi₂.trans (Time.scale_mono hn (by norm_num))
    have schedule := history.policy_schedule hx
    obtain ⟨hk,hb⟩ := Policy.j2 hn hi hi₁ hi₂
    rw [hk,hb] at schedule
    exact ⟨schedule,by rw [← rate_j2 hi₁ hi₂]; exact bounds i hi⟩
  · intro i hi hi₂ hi₃
    have hx : (i : ℝ) ≤ Real.sqrt n := by
      rw [← Time.scale_sqrt]
      exact hi₃.trans (Time.scale_mono hn (by norm_num [Time.cutoff]))
    have schedule := history.policy_schedule hx
    obtain ⟨hk,hb⟩ := Policy.j3 hn hi hi₂ hi₃
    rw [hk,hb] at schedule
    exact ⟨schedule,by rw [← rate_j3 hn hi₂ hi₃]; exact bounds i hi⟩
  · intro i hi hi₃ hi₄
    have schedule := history.policy_schedule hi₄
    obtain ⟨hk,hb⟩ := Policy.near hn hi hi₃ hi₄
    rw [hk,hb] at schedule
    exact ⟨schedule,by rw [← rate_near hn hi₃ hi₄]; exact bounds i hi⟩
  · intro i hi hi₄
    rw [← rate_long hn hi₄,← history.long_single hi₄]
    exact bounds i hi
  · rw [total]
    rfl

end GMP.Outer
