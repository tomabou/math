import NR15.Tier.XvCount
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill
open Postorder.Split Contacts.Remap
open NR15.Radius
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k o t m b l r : ℕ}
  {x y : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool} {μ : Fin n → Prop}
  {i j : Fin n} {δ : ℤ} {v : Fast.Totals} {earliest : Mem ℕ}
  {root : Fin n → Fin n} {H H' : Form F (Fin n → F)} {color : Fin n → Bool}
  {ι : Type*} {T : ι → ℝ}
variable [NeZero n]
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)



theorem amount_none (d : o ≤ t) (w : t ≤ x.count) :
    Fast.amount (Fast.totals x) t o = 0 :=
  Nat.sub_eq_zero_of_le (Fast.grows d w)

theorem slice (h : Fast.Good x vs) (d : x.width = n) (p : k < vs.1.1)
    (u : ks ≤ o) (e : o ≤ ke) (i : Fin n) :
    (R).tall o i = (R).tall ks i +
      (Fast.amount (Fast.totals x) (vs.2.1 k i.val) o : ℤ) := by
  have b : i.val < x.width := d.symm ▸ i.isLt
  obtain ⟨g,c⟩ := h.inside _ p _ b
  have z := h.partition.upper p
  induction o,u using Nat.le_induction with
  | base =>
    rw [amount_none g (c.trans z),Nat.cast_zero,add_zero]
  | succ o u ih =>
    have y : o < ke := e
    have f : i ∈ (R).zone o ↔ vs.2.1 k i.val ≤ o := h.live k p o u y _ b
    rw [Route.tall_next,ih y.le]
    by_cases t : vs.2.1 k i.val ≤ o
    · rw [ite_eq_left (f.mpr t),Fast.plus_amount t (y.trans_le z),Nat.cast_add,add_assoc]
      rfl
    have a : o+1 ≤ vs.2.1 k i.val := Nat.lt_of_not_ge t
    rw [ite_eq_right (mt f.mp t),amount_none a (c.trans z),
      amount_none (Nat.le_of_lt a) (c.trans z),add_zero]

theorem total (h : Fast.Good x vs) (d : x.width = n) (p : k < vs.1.1) (i : Fin n) :
    (R).tall ke i = (R).tall ks i +
      (Fast.amount (Fast.totals x) (vs.2.1 k i.val) ke : ℤ) :=
  slice h d p (h.partition.step _ p).le le_rfl i

theorem entered (h : Fast.Good x vs) (d : x.width = n) (p : k < vs.1.1)
    (e : 0 < Fast.amount (Fast.totals x) (vs.2.1 k i.val) ke) :
    i ∈ (R).zone (Runs.tip vs.1 k) := by
  have b : i.val < x.width := d.symm ▸ i.isLt
  have u := h.partition.lower p
  have y : Runs.tip vs.1 k < ke := (h.partition.next p).le
  apply (h.live k p _ u y _ b).mpr
  by_contra! d₀
  have v := h.partition.upper p
  have l := h.partition.next p
  have z := (h.inside k p _ b).2
  rw [amount_none (by omega) (z.trans v)] at e
  exact (Nat.lt_irrefl _ e).elim

end NR15.Ruler
