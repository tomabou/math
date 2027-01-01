import FastLDMI.Material.Stream

/-!
# Sparse materialization of a pending forest, V5 §3.1

An instruction stream contains alternating entries, ordinary hub
congruences and general simultaneous sparse changes. Only ordinary
changes count toward interval overlap. The same timed program has
the thin bound with M a square-root envelope, or the dense bound
with M = u a fourth-root envelope.

At a chunk boundary the complete table is materialized. There is no
assumption limiting the total number of general source columns.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}
variable {G : Sq K m} {L : ℕ}

omit [Field K] in
theorem effort_le (C ε : ℝ) (r : u ≤ M) (a : width xs ≤ L*m+breadth xs) :
    effort C ε (scale m) u M xs ≤
      (L+8)*price C ε (scale m)*(scale m*u+M*breadth xs)+600*xs.length+16 := by
  unfold effort
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  rw [Nat.mul_comm (L+8),Nat.mul_assoc (price ..) (L+8)]
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul_right (4*u) a
  have g := Nat.mul_le_mul_right (breadth xs) r
  unfold scale
  nlinarith [Nat.zero_le (L*M*breadth xs)]

theorem process (z : Regime d ε C H (scale m) u M) (a : Alt G)
    (g : Legal xs H) (r : u ≤ M) (b : width xs ≤ L*m+breadth xs) :
    (materialize d H G xs).value = applyList G xs ∧
    (materialize d H G xs).cost ≤
      (L+8)*price C ε (scale m)*(scale m*u+M*breadth xs)+600*xs.length+16 := by
  obtain ⟨x,y⟩ := materialize_spec z a g
  exact ⟨x,y.trans (effort_le _ _ r b)⟩

end
end FastLDMI.Material
