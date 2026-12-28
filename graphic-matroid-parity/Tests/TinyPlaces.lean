import GMP.Audit.Powers

/-!
# Place values in the candidate scan

The maximal four-coordinate label is valid even for an arbitrary
row number. Bounding the costed digit extractions that form the label
also uses the actual loop limits.
-/

namespace GMP.Near.PlaceChecks

open GMP.Audit GMP.Audit.Arithmetic GMP.Near.Micro

/-- Every prefix of a concrete power loop with these parameters is bounded. -/
def SafeAt (N r t : ℕ) :=
  ∀ {X : Type} {w p n : X → ℕ} (x : X) (base : Code w p) (len : Code w n),
    p x = r → n x = t → ∀ i ≤ (len.run x).1, (Powers.partialProduct base x i).1 ≤ N

variable {N s r t : ℕ} {d : Tiny.Shape}

theorem safe (h : Prefixes N r t) : SafeAt N r t := by
  rintro X w p n x base len rfl rfl
  exact Powers.partial_le base len x h

theorem scan (h : Ranges N s d) (q : Tiny.Packet) (i : ℕ) (row : i < d.1) :
    let p := Tiny.radix d
    SafeAt N 2 (Tiny.labelCode.run (d,q,i)).1 ∧
      (∀ t < 5, SafeAt N p (i*5+t)) ∧
      (∀ j < d.2, ∀ t < 4, SafeAt N p (j*4+t)) ∧
      (∀ j < 32, SafeAt N p j ∧ SafeAt N p (i*5+j%4)) ∧
      (∀ j < d.1*5, SafeAt N p j) := by
  rw [Tiny.labelCode.value]
  refine ⟨safe (h.mask q i),?_,?_,?_,?_⟩
  · intro t ht
    exact safe (h.packet.shorten (by omega))
  · intro j hj t ht
    exact safe (h.packet.shorten (by omega))
  · intro j hj
    exact ⟨safe (h.packet.shorten (by omega)),safe (h.packet.shorten (by omega))⟩
  · intro j hj
    exact safe (h.packet.shorten (by omega))

/-- A row beyond the loop can call for an arbitrarily
large first place while leaving the final mask exponent small. -/
theorem outside (d : Tiny.Shape) (q : Tiny.Packet) (N : ℕ) :
    ∃ i, d.1 ≤ i ∧ (Tiny.labelCode.run (d,q,i)).1 < Tiny.cells d ∧ N < Tiny.radix d^(i*5) := by
  refine ⟨d.1+N,Nat.le_add_right _ _,?_,?_⟩
  · rw [Tiny.labelCode.value]
    exact Tiny.label_lt _
  · have low : 2 ≤ Tiny.radix d := by unfold Tiny.radix; omega
    exact (Nat.lt_two_pow_self (n:=N)).trans_le
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : N ≤ (d.1+N)*5)).trans
        (Nat.pow_le_pow_left low _))

end GMP.Near.PlaceChecks
