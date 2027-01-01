import FastLDMI.Blocking.RootAdvance

namespace FastLDMI.Blocking.Root.Deck
open MM

variable {K : Type} [Field K] [DecidableEq K] {m n k P : ℕ} {s : Shape n}

/-- Keep one extra width in reserve, since that layer will be both
the column side of one rectangle and the row side of the next. -/
theorem advance_le (d : Deck K k s) (u : Duo n) (a : s.Path) (hp : 1000*(k+3) ≤ P) :
    (d.advance u a).cost + P * ((d.advance u a).value.reserve + (n+1)) ≤
      P * d.reserve + 4 * (P * s.size) := by
  induction d with
  | base l =>
    simp only [advance,Term.run_eq,delete_work,reserve,Shape.size,Nat.mul_zero]
    nlinarith
  | @step m n sh d b t l ih =>
    have prev := ih a.2 a.1
    have ref := Refresh.run_le (Buffer.insert.val (b,a.2,u)) (d.advance a.2 a.1).value.flags t
      (P := P) (by omega)
    have ins := (Buffer.insert_le (K := K) (m := m) (n := n) (k := k)).trans
      (show 1000*(m+n+1)*(k+1) ≤ P*(m+n+1) by
        rw [Nat.mul_right_comm]
        exact Nat.mul_le_mul_right _ (by omega))
    simp only [advance,Term.run_eq,reserve,Shape.size,Nat.mul_add,Nat.mul_one] at prev ref ins ⊢
    omega

end FastLDMI.Blocking.Root.Deck
