import GMP.Near.Tiny.Check
import GMP.Greedy.Find

/-!
# A retry loop with a two-scalar cursor

The body has a uniform scalar bound. Only actual iterations are
charged. The fuel prevents divergence independently of any input
assumptions. On valid inputs a descending potential certifies that
the successful stop occurs before the fuel runs out.
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev Pair := ℕ × ℕ

variable {X : Type} {n : X → ℕ} {step : X × Pair → Pair × Bool}

def retry (n : X → ℕ) (p : Formula Bit step) (z : X × Pair) :=
  repeatUntil (n z.1) (fun _ s => Cost.bind (p.run (z.1,s)) ret) z.2

theorem checkedRetry (bound : View Bit n) (p : Formula Bit step) :
    Checked Bit (fun z => keep z.1 (retry n p z)) := by
  have tick : Checked Bit (fun z : ℕ × X × Pair =>
      Greedy.carried z.2.1 (Cost.bind (p.run z.2) ret)) := by
    have out : Move Bit (fun z : (ℕ × X × Pair) × Pair × Bool =>
        ((z.1.2.1,z.2.1),z.2.2)) := by certify_cost
    exact .bind (.input (.snd .arg) p.check) (.value out)
  exact Greedy.checkedUntil (body := fun _ x s => Cost.bind (p.run (x,s)) ret) bound tick

structure Descends (P Q : Pair → Prop) (f g : Pair → ℕ) (step : Pair → Pair × Bool) : Prop where
  stop : ∀ s, P s → (step s).2 = true → Q (step s).1 ∧ g (step s).1 ≤ f s
  again : ∀ s, P s → (step s).2 ≠ true → P (step s).1 ∧ f (step s).1 < f s

theorem retry_spec (p : Formula Bit step) : ∃ C, ∀ n x s (P Q : Pair → Prop) f g,
    Descends P Q f g (fun s => step (x,s)) → P s → f s < n x →
    let z := retry n p (x,s)
    Q z.1 ∧ z.2+C*g z.1 ≤ C*(f s+1) := by
  obtain ⟨B,cost⟩ := p.bounded
  refine ⟨B+4,?_⟩
  intro n x s P Q f g h hs fuel
  suffices aux : ∀ k i s, P s → f s < k →
      let z := untilFrom (fun _ t => Cost.bind (p.run (x,t)) ret) k i s
      Q z.1 ∧ z.2+(B+4)*g z.1 ≤ (B+4)*(f s+1) from aux (n x) 0 _ hs fuel
  intro k
  induction k with
  | zero => intro i s _ h; omega
  | succ k ih =>
    intro i s ok lt
    have time := cost (x,s)
    rw [untilFrom]
    simp only [Cost.bind_val,Cost.bind_cost,ret,p.value]
    split
    next stop =>
      obtain ⟨q,le⟩ := h.stop _ ok stop
      refine ⟨q,?_⟩
      have bound := Nat.mul_le_mul_left (B+4) le
      dsimp only at *
      rw [Nat.mul_succ _ (f s)]
      omega
    next more =>
      obtain ⟨next,decrease⟩ := h.again _ ok more
      obtain ⟨q,paid⟩ := ih (i+1) _ next (by omega)
      refine ⟨q,?_⟩
      have bound := Nat.mul_le_mul_left (B+4) (Nat.succ_le_of_lt decrease)
      dsimp only at *
      simp only [Nat.succ_eq_add_one] at bound
      rw [Nat.mul_succ _ (f s)]
      omega

end GMP.Near.Tiny
