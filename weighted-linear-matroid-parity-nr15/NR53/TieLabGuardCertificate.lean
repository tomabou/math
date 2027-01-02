import NR53.TieLabGuardCredit

/-! Only gains survive in the absence of a watch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Outer.Guard
open Finset Snapshot Phase Packing Substitute.Pool Ordinary
open NR53.Interval NR53.Interval.Restarting
open Recovery.Extract Renew Restitch Repair.Actual
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
  {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
  {c : Fin a.1.2 → ℤ} {n N j : ℕ} {issuer : Phys.Uncut.Issuer F}
  {solver : Sparse.Input F → Sparse.Stage F}
  {b f : NR53.Counts} {z : Slim.Start F}
variable {x y₀ : Cell F}
  {B : ℕ} {A₀ : Mat F a.1.1 a.1.2}
  {q : Call F} {E : ℕ}

theorem progress (b : x.1 = true) (m : interrupted a x = false)
    (act : (step d solver a x).1 = true) :
    awake a x = true ∧ removes d a x = true ∧ step d solver a x = pivot d a x := by
  cases l : awake a x
  · simp [step,b,m,l,idle] at act
  cases n : removes d a x
  · simp [step,b,m,l,n,idle] at act
  exact ⟨rfl,rfl,by simp [step,b,m,l,n]⟩

theorem below_five (h : a.2.1.1^8 < a.2.1.2) (p : 0 < a.2.1.1) :
    a.2.1.1^5 ≤ a.2.1.2 :=
  (Nat.pow_le_pow_right p (by decide : 5 ≤ 8)).trans h.le

theorem clean_next (t : a.2.1.1^5 ≤ a.2.1.2)
    (q : interrupted a (pivot d a x) = false) :
    errorCount (head a x) (update d (head a x) (state x)) < radius (head a x) := by
  change (decide (a.2.1.1^5 ≤ a.2.1.2) &&
    decide (radius (head a x) ≤ errorCount (head a x) (update d (head a x) (state x)))) = false at q
  simpa only [t,decide_true,Bool.true_and,decide_eq_false_iff_not,not_le] using q

/-! A short successful retry consumes one binary digit. -/
theorem high_advance (v : Model a A c L N x) (dec : Decoder k δ d) (p : 32 ≤ k)
    (t : a.2.1.1^8 < a.2.1.2) (b : x.1 = true) (j : interrupted a x = false)
    (m : awake a x = true) (z : removes d a x = true) :
    units a x (pivot d a x) + saved a A c L (pivot d a x) ≤
      saved a A c L x + extra a (released a x (pivot d a x)) (receipt a x) := by
  by_cases h : a.2.1.1^8 ≤ released a x (pivot d a x)
  · exact upper_covered t (h.trans (Nat.le_add_right _ _))
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [units,saved,saved]
  have e : (pivot d a x).1 = true := rfl
  simp only [b,e,t,j,Bool.false_eq_true,ite_true,ite_false]
  cases l : interrupted a (pivot d a x)
  · have u := below_five t v.view.positive
    have n := retry v.view (v.opened dec j m) dec p u (of_decide_eq_true z)
      (not_le.mp h) (clean_next u l)
    have g := Nat.mul_le_mul_right (a.2.1.1^16) (Nat.add_le_add_right n 1)
    rw [Nat.succ_mul] at g
    rw [Nat.add_comm]
    exact g
  rw [ite_eq_left (rfl : true = true),add_zero,Nat.succ_mul]
  exact Nat.le_add_left _ _

/-! The same potential pays for all fixed-price calls from the outside bands. -/
def Side (a : Settings) := a.2.1.2 < a.2.1.1^5 ∨ a.2.1.1^8 < a.2.1.2

theorem Model.balance (v : Model a A c L N x) (dec : Decoder k δ d) (p : 32 ≤ k)
    (t : Side a) :
    units a x (step d solver a x) + saved a A c L (step d solver a x) ≤
      saved a A c L x + extra a (released a x (step d solver a x)) (receipt a x) := by
  cases b : x.1
  · simp [step,b,units]
  rcases t with t|t
  · apply low_credit t b
    intro act
    obtain ⟨_,z,w⟩ := progress b (low_never t) act
    rw [w]
    exact Nat.sub_pos_of_lt (of_decide_eq_true z)
  cases j : interrupted a x
  · cases h : (step d solver a x).1
    · exact (upper_idle t j h).trans (Nat.le_add_right _ _)
    obtain ⟨m,z,w⟩ := progress b j h
    rw [w]
    exact high_advance v dec p t b j m z
  exact observed t b j

/-! Count the actual loop steps including zero-charge idle iterations. -/
section
open Period.Stock

def tick (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F) (a : Settings)
    (x : Cell F) (i : ℕ) :=
  units a (run d solver a x i) (run d solver a x (i+1))

def total (d : Reader F) (solver : Sparse.Input F → Sparse.Stage F)
    (a : Settings) (x : Cell F) (n : ℕ) :=
  ∑ i ∈ range n, tick d solver a x i

def debit (a : Settings) (x y : Cell F) (b : NR53.Counts) :=
  reserve a + extra a (released a x y) b

theorem release_step (v : Model a A c L N x) (dec : Decoder k δ d)
    (svc : Phys.Uncut.Issuer F) (supply : Forest.Solves solver) (size : 165 ≤ N)
    (n : ℕ) :
    released a x (run d solver a x (n+1)) =
      released a x (run d solver a x n) +
      released a (run d solver a x n) (run d solver a x (n+1)) := by
  have h := v.nonincreasing dec svc supply size n
  have h' := v.sub dec svc supply size n
  unfold released
  omega

/-! Telescoping at fixed prices across all observations and short retries. -/
section
variable (v : Model a A c L N x) (dec : Decoder k δ d)
    (svc : Phys.Uncut.Issuer F) (supply : Forest.Solves solver) (size : 165 ≤ N)
    (pp : 32 ≤ k) (side : Side a)

include v dec svc supply size pp side

theorem Model.amortized (n : ℕ) :
    total d solver a x n + saved a A c L (run d solver a x n) ≤
    debit a x (run d solver a x n) (counts d solver a x n) := by
  induction n with
  | zero =>
    rw [total,sum_range_zero,zero_add]
    exact saved_bound.trans (Nat.le_add_right _ _)
  | succ n ih =>
    rw [debit,release_step v dec svc supply size,counts,Meter.accumulated,extra_add]
    rw [total,sum_range_succ]
    let z := run d solver a x n
    have step₀ : tick d solver a x n + saved a A c L (run d solver a x (n+1)) ≤
        saved a A c L z +
        extra a (released a z (run d solver a x (n+1))) (receipt a z) := by
      unfold tick
      rw [run]
      exact (v.trace dec svc supply size n).1.balance dec pp side
    rw [Nat.add_assoc,← Nat.add_assoc (reserve a)]
    exact (Nat.add_le_add_left step₀ _).trans (by
      rw [← Nat.add_assoc]
      exact Nat.add_le_add_right ih _)

theorem Model.amortized_bound :
    total d solver a x (fuel a) ≤
    debit a x (finish d solver a x) (counts d solver a x (fuel a)) :=
  (Nat.le_add_right _ _).trans (v.amortized dec svc supply size pp side (fuel a))

end

end

/-! A completed scan certifies both old and new stopping rules with the same cost history. -/
structure Certified (a : Settings) (A : Mat F a.1.1 a.1.2)
    (c : Fin a.1.2 → ℤ) (L : Prices a.1.1 h) (N : ℕ)
    (x y : Cell F) (b : NR53.Counts) (n : ℕ) : Prop where
  final : Model a A c L N y
  closed : Exhausted A (weight a c y) L (selected (head a y) (state y)) (remain a y)
  origin : a.2.1.2 < a.2.1.1^5 → (remain a y).card = (remain a x).card →
    Exhausted A (weight a c x) L (selected (head a x) (state x)) (remain a x)
  history : ∀ j, Prefix A c (entry a x L j) (entry a y L j) b
  amount : n ≤ debit a x y b

theorem Model.certified (v : Model a A c L N x) (dec : Decoder k δ d)
    (svc : Phys.Uncut.Issuer F) (supply : Forest.Solves solver) (size : 165 ≤ N)
    (pp : 32 ≤ k) (side : Side a) :
    Certified a A c L N x (finish d solver a x)
      (counts d solver a x (fuel a)) (total d solver a x (fuel a)) := by
  obtain ⟨q,g⟩ := v.finished dec svc supply size
  exact ⟨q,q.endAt g,
    fun h => v.unchanged dec svc supply size (low_never h),
    fun j => v.history dec svc supply size j (fuel a),
    v.amortized_bound dec svc supply size pp side⟩

end NR53.Branched.Rescan.Outer.Guard
