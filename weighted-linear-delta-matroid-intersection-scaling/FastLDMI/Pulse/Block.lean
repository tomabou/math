import FastLDMI.Pulse.Rule

/-! # Charging a straight-line block with input-dependent subroutines -/
namespace FastLDMI.Pulse
variable {A B : Type} {p : Pulse A} {q : A → Pulse B} {m n : ℕ}

theorem block (h : p.time ≤ n) (r : ∀ a, (q a).time ≤ m) :
    (p >>= q).time ≤ n+1+m := by
  rw [bind_time]
  exact Nat.add_le_add (Nat.add_le_add_right h _) (r _)

theorem local_block {x : A} (r : ∀ a, (q a).time ≤ m) :
    (ref x >>= q).time ≤ 2+m := block le_rfl r

end FastLDMI.Pulse
