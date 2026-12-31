import Rank2.Uniform.Choice

/-! A bounded search for a solution to the synthesis problem. No
termination proofs or choices of analytic constants are arguments. -/
set_option autoImplicit false
namespace Rank2.Synth

def tryFirst {α : Type*} (f : ℕ → Option α) : ℕ → ℕ → Option α
  | 0, _ => none
  | r+1, j => match f j with
    | some t => some t
    | none => tryFirst f r (j+1)

theorem tryFirst_first {α : Type*} {f : ℕ → Option α} {k : ℕ}
    (ok : (f k).isSome = true) (prior : ∀ j < k, (f j).isSome ≠ true)
    (r j : ℕ) (hj : j ≤ k) :
    tryFirst f r j = if k < j+r then f k else none := by
  induction r generalizing j with
  | zero => rw [tryFirst,ite_eq_right (by omega)]
  | succ r ih =>
    rw [tryFirst]
    rcases hj.eq_or_lt with rfl|h
    · rw [ite_eq_left (by omega)]
      cases he : f j with
      | none => simp [he] at ok
      | some => rfl
    · have he : f j = none := by
        cases hq : f j with
        | none => rfl
        | some => exact False.elim (prior j h (by simp [hq]))
      rw [he]
      simpa only [show j+1+r = j+(r+1) by omega] using ih (j+1) h

variable {s n p m : ℕ} {full : Bool}

def propose (s n p m : ℕ) (full : Bool) (k : ℕ) : Option (Candidate n p m) :=
  strategy n p m full ((tune s k).work n p m full) ((tune s k).limit n p m)

theorem first_option (hs : Covered s) (r : ℕ) :
    tryFirst (propose s n p m full) r 0 =
      if best hs n p m full < r then some (select (setting_ok hs n p m full)) else none := by
  have ok : (propose s n p m full (best hs n p m full)).isSome = true :=
    Nat.find_spec (termination hs n p m full)
  have prior : ∀ j < best hs n p m full, (propose s n p m full j).isSome ≠ true :=
    fun _ h => Nat.find_min (termination hs n p m full) h
  rw [tryFirst_first ok prior r 0 (Nat.zero_le _),Nat.zero_add]
  split
  · exact (Option.some_get ok).symm
  · rfl

end Rank2.Synth
