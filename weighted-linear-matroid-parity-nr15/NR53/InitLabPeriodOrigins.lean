import NR53.InitLabPeriodLocked
import NR53.InitLabPeriodStripAt
import NR53.CountHead

/-! An unchanged bottom segment is charged once even when the new top belongs to a different part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Reader Phys.Reader.Collect Phys.Roll
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H d D t N : ℕ}
  {x y z : Cabinet F} {c : Stock F} {i : Fin n} {μ ρ : Fin n → ℕ}

theorem leads_budget (g h : Pile F) (k i j l : ℕ)
    (b : k ≤ g.2.1)
    (f : ∀ a < k, g.2.2 a = h.2.2 a) :
    Pile.leads h i j ≤ Pile.leads g i l + (h.2.1-k) + 1 := by
  let p (h : Pile F) (a : ℕ) := if (h.2.2 (a+1)).2.1 = i then 1 else (0:ℕ)
  let a := min (h.2.1-1) (k-1)
  have s : ∑ r ∈ range a, p h r ≤ Pile.oldPins g i := by
    have w : ∑ r ∈ range a, p h r = ∑ r ∈ range a, p g r := by
      apply sum_congr rfl
      intro r t
      have u : r < k-1 := (mem_range.mp t).trans_le (min_le_right _ _)
      unfold p
      rw [f (r+1) (by omega)]
    rw [w]
    exact sum_le_sum_of_subset (range_mono (show a ≤ g.2.1-1 from
      (min_le_right _ _).trans (Nat.sub_le_sub_right b _)))
  have t : ∑ r ∈ range (h.2.1-1-a), p h (a+r) ≤ h.2.1-k := by
    have q := sum_le_sum (s:=range (h.2.1-1-a)) (fun r _ =>
      (show p h (a+r) ≤ 1 by unfold p;split <;> omega))
    rw [sum_const,card_range,smul_eq_mul,mul_one] at q
    exact q.trans (by unfold a;omega)
  have e : Pile.oldPins h i ≤ Pile.oldPins g i + (h.2.1-k) := by
    change ∑ r ∈ range (h.2.1-1), p h r ≤ _
    have b : a ≤ h.2.1-1 := min_le_left _ _
    rw [← Nat.add_sub_of_le b,sum_range_add]
    exact Nat.add_le_add s t
  unfold Pile.leads
  split_ifs <;> omega

structure Prior (n N : ℕ) (c : Stock F) (x y : Cabinet F) : Prop where
  count : Collect.mass n (Roll.layer x) ≤ 120*N
  depth : ∀ i : Fin n, (x.2 i.val).2.1 ≤ 200*(N+1)^2
  virtual : ∀ i : Fin n, c.virtual i.val = true → c.mark i.val ≤ 1
  height : ∀ i : Fin n, c.virtual i.val ≠ true → c.mark i.val ≤ (x.2 i.val).2.1
  fixed : ∀ i : Fin n, c.virtual i.val ≠ true →
    ∀ k < c.mark i.val, (x.2 i.val).2.2 k = (y.2 i.val).2.2 k

theorem Prior.still (u : Prior n N c x y) (q : Untouched (fun i : Fin n => c.mark i.val) y z) :
    Prior n N c x z :=
  ⟨u.count,u.depth,u.virtual,u.height,fun i v k e => (u.fixed i v k e).trans (q i k e)⟩

end NR53.Branched.Rescan.Period
