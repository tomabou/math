import FastLDMI.Numeric.Dispatch.TailCount

/-!
# Sum of the square-root width costs in the tail

Multiplication by the common lower endpoint T makes every estimate an
integer inequality. Widths in the small range use the actual accepted
length, not a bound on the largest possible length. The proof applies
the pointwise product inequality and then the exact stage count.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling

theorem product_sq (x y : ℕ) : x*y ≤ x^2 + y^2 := by
  rw [Nat.pow_two,Nat.pow_two]
  rcases Nat.le_total x y with h|h
  · exact (Nat.mul_le_mul_right y h).trans (Nat.le_add_left ..)
  · exact (Nat.mul_le_mul_left x h).trans (Nat.le_add_right ..)

theorem root_product (M T d : ℕ) :
    T*(M*root d) ≤ M^2 + (3*T^2*d+T^2) := by
  have r : root d ^ 2 ≤ 3*d+1 := by
    have := Nat.sqrt_le' d
    have := Nat.sqrt_le_self d
    rw [root,add_sq]
    omega
  rw [show T*(M*root d) = M*(T*root d) by ring]
  refine (product_sq ..).trans (Nat.add_le_add_left ?_ _)
  rw [Nat.mul_pow]
  refine (Nat.mul_le_mul_left (T^2) r).trans ?_
  exact le_of_eq (by ring)

theorem lower_one {n M Q a f : ℕ} {z : Zone} {e : Event}
    (cost : Rate M Q a f)
    (sq : M^2 ≤ 4*n) (range : z.1 ≤ 128*M)
    (cap : z.cap = if Q ≤ z.1 then some (Zone.span n z.1) else none)
    (paid : z.1*e.width ≤ e.bill.rent) :
    z.1 * below M a z e ≤ 300000*f*n + z.1*(3*e.bill.spent) := by
  have tz : z.1^2 ≤ 65536*n := by
    have h := Nat.pow_le_pow_left range 2
    rw [Nat.mul_pow] at h
    omega
  have le : n ≤ f*n := by simpa using Nat.mul_le_mul_right n cost.pos
  have add (k : ℕ) (h : z.1*k ≤ 300000*f*n + z.1*(3*e.bill.rent)) :
      z.1 * (k + e.bill.up + e.bill.down) ≤ 300000*f*n + z.1*(3*e.bill.spent) := by
    unfold Bill.spent
    rw [Nat.mul_add z.1, Nat.mul_add z.1,Nat.mul_add 3,Nat.mul_add 3,
      Nat.mul_add z.1, Nat.mul_add z.1,
      show z.1*(3*e.bill.up) = 3*(z.1*e.bill.up) by ring,
      show z.1*(3*e.bill.down) = 3*(z.1*e.bill.down) by ring]
    omega
  unfold below
  apply add
  rw [cap]
  by_cases mid : Q ≤ z.1
  · simp only [if_pos mid]
    have h := Zone.span_upper n z.1
    rw [← Nat.pow_two, Nat.mul_comm (Zone.span n z.1)] at h
    have k := root_product M z.1 (Zone.span n z.1)
    rw [Nat.mul_assoc 3] at k
    rw [Nat.mul_assoc 300000]
    omega
  · simp only [if_neg mid]
    have bound : z.1*(M*a) ≤ 4*(f*n) := by
      rw [show z.1*(M*a) = (z.1*a)*M by ring]
      calc
        _ ≤ (f*M)*M := Nat.mul_le_mul_right _
          ((Nat.mul_le_mul_right _ (Nat.le_of_not_ge mid)).trans cost.low)
        _ = f*M^2 := by ring
        _ ≤ f*(4*n) := Nat.mul_le_mul_left _ sq
        _ = 4*(f*n) := by ring
    have h := Nat.mul_le_mul_left z.1 paid
    rw [← Nat.mul_assoc,← Nat.pow_two] at h
    have k := root_product M z.1 e.width
    rw [Nat.mul_assoc 3] at k
    rw [Nat.mul_add M,Nat.mul_add z.1,Nat.mul_assoc 300000,
      show z.1*(3*e.bill.rent) = 3*(z.1*e.bill.rent) by ring]
    omega

namespace Engine

variable {I K X : Type} {t m : ℕ} [Fintype I] [DecidableEq I] [Field K]
    {E : Engine t m I K X} {x y : Node t m X} {A : Mat (Axes (Fin t) I) K}
    {b : I → ℤ} {w : Window} {r : Route m} {a : Clock}
    {es : List Event} {e : Event} {u f : ℕ}

theorem Fact.low (s : E.System A b) (cur : E.Current A b w x) (n : E.Normal y A b)
    (p : E.Fact b w x y r e) (low : w.zone.high = false) (cost : Rate E.data.M E.Q u f) :
    w.zone.1 * stageWeight E.data.M u w.zone e ≤
      300000*f*E.n + w.zone.1*(3*e.bill.spent) := by
  rw [stageWeight,if_neg (by simp [low])]
  apply lower_one cost s.square (cur.tail_size low) (cur.cap_eq low)
  by_cases done : r ≠ .again
  · rw [(p.closing done).1,Nat.mul_zero]
    exact Nat.zero_le _
  have eq := Classical.byContradiction done
  subst r
  rw [p.paid]
  exact Nat.mul_le_mul_right _ (cur.next n p).inside.2.1

theorem Book.low_aux (s : E.System A b) (h : E.Book A b w x y r a es)
    (low : w.zone.high = false) (cost : Rate E.data.M E.Q u f) :
    w.zone.1 * stages E.data.M u w.zone es ≤
      es.length*(300000*f*E.n) + w.zone.1*(3*(bill es).spent) := by
  induction h with
  | stop cur _ n p _ =>
    simpa [stages,bill,Bill.add_spent,show Bill.zero.spent = 0 by rfl] using
      p.low s cur n low cost
  | next cur _ p tail ih =>
    have k := p.low s cur tail.start.normal low cost
    unfold stages at *
    simp only [List.map_cons,List.sum_cons,List.length_cons,bill,Bill.add_spent,
      Nat.add_mul,Nat.one_mul,Nat.mul_add] at k ih ⊢
    omega

theorem Book.lower (s : E.System A b) (h : E.Book A b w x y r a es)
    (low : w.zone.high = false) (cost : Rate E.data.M E.Q u f) :
    stages E.data.M u w.zone es ≤ 4200003*f*(E.n + (bill es).spent) := by
  have k := h.count low
  have l : (bill es).rent ≤ (bill es).spent := by unfold Bill.spent; omega
  have big : (bill es).spent ≤ f*(bill es).spent := by
    simpa using Nat.mul_le_mul_right (bill es).spent cost.pos
  apply Nat.le_of_mul_le_mul_left _ h.start.floor_pos
  calc
    _ ≤ es.length*(300000*f*E.n) + w.zone.1*(3*(bill es).spent) := h.low_aux s low cost
    _ = 300000*f*(E.n*es.length) + w.zone.1*(3*(bill es).spent) := by ring
    _ ≤ 300000*f*(w.zone.1*(14*E.n + (bill es).spent)) + w.zone.1*(3*(bill es).spent) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (k.trans (Nat.mul_le_mul_left _
        (Nat.add_le_add_left l _)))) _
    _ ≤ 300000*f*(w.zone.1*(14*E.n + 14*(bill es).spent)) +
        w.zone.1*(3*(f*(E.n + (bill es).spent))) := by
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        omega
      · apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        rw [Nat.mul_add]
        omega
    _ = _ := by ring

end Engine
end FastLDMI.Numeric.Dispatch
