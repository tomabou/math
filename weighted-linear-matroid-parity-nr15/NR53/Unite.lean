import NR53.Together

/-! A union retains the first passive coordinate, releases the rest
and preserves all previous candidates. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs.Compatible
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {a : H} {d : I → Prop}
  (m : Compatible E M a d)
omit [Fintype U] in
theorem leader_eq (k : H) :
    R.leader (merge M a d) k = R.leader M (fromCell M a d k) := by
  unfold leader merge fromCell; split <;> rfl

include m

theorem valid_after : Board E (merge M a d) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,m.first⟩
  · intro k
    rw [leader_eq,merge_congr (m.valid.anchor _)]
    rw [fromCell]
    split
    next h => rw [merge,merge,ite_eq_left m.retained,ite_eq_left h]
    · rfl
  · intro k w
    rw [leader_eq]
    rw [merge] at w
    rw [fromCell]
    split at w
    next h => exact (w trivial).elim
    next h => rw [ite_eq_right h]; exact m.valid.alone k w
  · intro k
    rw [merge]; split
    · exact fun _ => m.left
    · exact m.valid.touched k
  · intro k
    rw [merge]; split
    · exact m.valid.nonzero a
    · exact m.valid.nonzero k
  · intro k
    rw [merge]; split
    · exact fun _ u => False.elim (u trivial)
    · exact m.valid.narrow k
  · intro k i h u
    rw [merge_entry]
    rw [Cell.live,merge_time] at h
    apply m.valid.before _ _ h
    rcases u with u|u
    · exact Or.inl (mt (m.live _).mpr u)
    · rw [merge_time (k := k)] at u
      exact Or.inr (lt_of_lt_of_le u (m.le _))
  · intro k l e
    rw [merge_time,merge_time] at e
    rw [merge_entry,merge_entry]
    exact m.valid.equal _ _ e
  · intro k
    rw [leader_eq]
    exact E.eqv.trans (m.origin k) (m.valid.refines _)
  · intro k h; exact m.valid.bright _ ((m.live k).mp h)
  · intro k
    rw [merge]; split
    next h => exact fun _ => (E.same (m.joins h)).mpr m.active
    · exact m.valid.large k

theorem retains {i : I} (u : R.permits M i) : R.permits (merge M a d) i := by
  refine ⟨(m.live _).mpr u.1,?_⟩
  simp only [merge]
  split
  next h =>
    change if True then i ≠ (M a).pin else _
    rw [ite_eq_left trivial]
    rintro rfl
    exact m.valid.passive a u
  · exact u.2

theorem preserves {k : H} (x : I → F)
    (h : ∀ i, x i ≠ 0 → M (R.ofAxis i) = M k)
    (u : (M k).live) (e : (M k).entry ⬝ᵥ x = 0) :
    (merge M a d k).entry ⬝ᵥ x = 0 := by
  have t := m.le k
  rw [merge_time] at t
  rw [merge_entry]
  rcases t.eq_or_lt with q|q
  · rw [m.valid.equal _ _ q,e]
  · have w := (m.live k).mpr u
    rw [Cell.live,merge_time] at w
    apply sum_eq_zero
    intro i _
    by_cases p : x i = 0
    · rw [p,mul_zero]
    · rw [m.valid.before _ i w (Or.inr (by rw [h _ p]; exact q)),zero_mul]

end NR53.Skew.Hubs.Compatible
