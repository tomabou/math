import Rank2.Forest.Potential

/-! Geometric retries and telescoping accounting at one numerical rank.
The scale is quadrupled, and a retry at scale s registers s distinct
old candidates to process. When the trial increases rank there is no
next state, so the final trial gets its own bound.
-/
set_option autoImplicit false
namespace Rank2.Forest.Charge

/-- Consecutive scales s,4s,...,last, together with their sum. -/
inductive Attempts : ℕ → ℕ → ℕ → Prop where
  | stop (s : ℕ) : Attempts s s s
  | retry {s last total : ℕ} : Attempts (4*s) last total → Attempts s last (s+total)

variable {s last total m c d starts merges jobs bans : ℕ} {A B : Counts m}

theorem Attempts.exact (h : Attempts s last total) : 3*total+s = 4*last := by
  induction h with
  | stop => omega
  | retry _ ih => omega

theorem Attempts.ge (h : Attempts s last total) : s ≤ last := by
  induction h with
  | stop => exact le_rfl
  | retry _ ih => omega

theorem Attempts.le (h : Attempts s last total) : total ≤ 2*last :=
  by have := h.exact; omega

/-- A bound on the number of new, distinct exclusion requests at the
last retry controls the final scale regardless of earlier retries. -/
def LastRetry (s last requests : ℕ) :=
  s = last ∨ ∃ r, last = 4*r ∧ r ≤ requests

theorem LastRetry.le (h : LastRetry s last jobs) : last ≤ s + 4*jobs := by
  rcases h with h|⟨r,h,h'⟩ <;> omega

/-- Opening a batch with target d. We include the mass of internal
witnesses in the initial budget. -/
def opening (c d starts jobs bans : ℕ) := d+c*(starts+jobs+bans)

theorem opening_bound (h : d ≤ 8*(starts+jobs)) :
    opening c d starts jobs bans ≤ (8+c)*(starts+jobs+bans) := by
  rw [opening,Nat.add_mul]
  omega

theorem trial_bound (h : Attempts s last total) (hs : s ≤ opening c d starts jobs bans)
    (hd : d ≤ 8*(starts+jobs))
    (hr : LastRetry s last jobs) :
    total ≤ 2*(12+c)*(starts+jobs+bans) := by
  have h₀ := opening_bound (c := c) (bans := bans) hd
  have h₁ := hr.le
  have h₂ := h.le
  rw [Nat.mul_assoc,Nat.add_mul]
  rw [Nat.add_mul] at h₀
  omega

/-- A turn that did not increase rank. Requests at the start and at
the last retry are allowed to overlap in this upper bound. -/
structure Turn (A B : Counts m) (c d work changes : ℕ) : Prop where
  progress : ∃ starts merges jobs bans s last,
    Transition A B starts merges jobs bans ∧ d ≤ 8*(starts+jobs) ∧
    s ≤ opening c d starts jobs bans ∧ Attempts s last work ∧
    LastRetry s last jobs ∧
    changes ≤ last + last + starts + merges + jobs + bans

/-- Per unit of potential, including the comparisons at the last attempt. -/
def multiplier (c : ℕ) := 8*(12+c)

variable {work changes : ℕ}

theorem Turn.pay (h : Turn A B c d work changes) :
    work + changes + d + multiplier c * potential B ≤ multiplier c * potential A := by
  obtain ⟨starts,merges,jobs,bans,s,last,ht,hd,hs₀,ha,hr,hc⟩ := h.progress
  have hs := trial_bound ha hs₀ hd hr
  have hge := ha.ge
  have hl := ha.exact
  have hf := Nat.mul_le_mul_left (multiplier c) ht.credit
  simp only [Nat.mul_add] at hf
  have hm : work + changes + d ≤
      multiplier c*starts + multiplier c*merges + multiplier c*jobs + multiplier c*bans := by
    simp only [multiplier,Nat.mul_assoc,Nat.mul_add,Nat.add_mul] at hs ⊢
    omega
  omega

/-- An arbitrary concatenation of accepted non-increasing turns. -/
inductive Chain (c d : ℕ) : Counts m → Counts m → ℕ → ℕ → ℕ → Prop where
  | empty (A : Counts m) : Chain c d A A 0 0 0
  | next {A B Z : Counts m} {w v W V n : ℕ} :
      Turn A B c d w v → Chain c d B Z W V n →
      Chain c d A Z (w+W) (v+V) (n+1)

theorem Chain.pay {count : ℕ} (h : Chain c d A B work changes count) :
    work + changes + count*d + multiplier c * potential B ≤ multiplier c * potential A := by
  induction h with
  | empty => simp
  | next first _ ih =>
    have := first.pay
    rw [Nat.succ_mul]
    omega

theorem Chain.bound {count : ℕ} (h : Chain c d A B work changes count) :
    work + changes + count*d ≤ 5 * multiplier c * m := by
  have he := h.pay
  have hb := Nat.mul_le_mul_left (multiplier c) (potential_le A)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 5] at hb
  omega

/-- It suffices that an opening trial is bounded by (8+c)m and that
there are at most m available trees for a final retry. -/
theorem final_trial (ha : Attempts s last total) (hs : s ≤ (8+c)*m)
    (hr : LastRetry s last m) : total ≤ 2*(12+c)*m := by
  have he := ha.le
  have hf := hr.le
  rw [Nat.mul_assoc]
  simp only [Nat.add_mul] at hs ⊢
  omega

end Rank2.Forest.Charge
