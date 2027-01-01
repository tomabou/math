import FastLDMI.Distance.Detect

/-! # Correctness of the constant-width walk -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor Polar Motion
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I] [Field K]
  [Fintype T] [Fintype I] [DecidableEq K]
  {B : Tree T W} {S : Chart T I K} {D : MatrixD (Axes T I) W}
  {x y : Store (Axes T I) K} {P : Finset W} {u : W → ℕ} {v : W} {n : ℕ}

def walk (axis : Axis (Axes T I)) (x : Store (Axes T I) K)
    (t : Finset (Axes T I)) : ℕ → Store (Axes T I) K
  | 0 => x
  | k+1 => (Arbor.Code.step axis (mate,walk axis x t k,t)).2

omit [DecidableEq T] [Fintype T] in
@[simp] theorem duration_zero (P : Finset W) : duration P 0 = 0 := by
  funext i; simp [duration]

omit [DecidableEq T] [Fintype T] in
theorem double_duration (P : Finset W) (n : ℕ) : double (duration P n) = duration P (2*n) := by
  funext i; by_cases p : i ∈ P <;> simp [duration,double,p]

omit [DecidableEq T] [Fintype T] in
theorem duration_le {i j : ℕ} (h : i ≤ j) : duration P i ≤ duration P j := by
  intro v; by_cases p : v ∈ P <;> simp [duration,p,h]

omit [DecidableEq W] [DecidableEq T] [Fintype T] in
theorem legal_le {v : W → ℕ} (l : B.Legal v) (h : u ≤ v) : B.Legal u :=
  fun i e => le_trans (Nat.add_le_add (h _) (h _)) (l i e)

namespace SetUp
variable (a : SetUp B S D x) (axis : Axis (Axes T I))
include a

theorem constant (legal : (twice B).Legal (duration P n))
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → (n : ℤ) ≤ g) :
    Travels (twice B) S D x (walk axis x (movers B S P) n) (duration P n) := by
  induction n with
  | zero => rw [walk,duration_zero]; exact a.start
  | succ k ih =>
    have w := ih (legal_le legal (duration_le (Nat.le_succ _)))
      (by intro i h g y; have := safe i h _ y; omega)
    rw [← duration_add] at legal ⊢
    exact a.tick (k := k) axis w legal (fun i e => if_pos e) (fun i e g q => by
      rw [duration,if_pos e]; have := safe i e _ q; omega)

theorem raise (legal : B.Legal (duration P n))
    (safe : ∀ v ∈ P, ∀ g, B.AtGap S v g → 2*(n : ℤ) ≤ g) :
    SetUp (B.shorten (duration P n)) (S.priceUp (B.prices (duration P n)))
      (shift (twice B) (double (duration P n)) D) (walk axis x (movers B S P) (2*n)) := by
  apply a.finish
  have l := twice_legal legal
  rw [double_duration] at l ⊢
  exact a.constant axis l (by simpa using safe)

theorem common {order : List W} {c : Option ℕ} (all : ∀ i, i ∈ order)
    (independent : B.Independent P) (width : B.Width S P false (B.limit c order) u)
    (e : v ∈ P) :
    SetUp (B.shorten u) (S.priceUp (B.prices u))
      (shift (twice B) (double u) D) (walk axis x (movers B S P) (2*u v)) := by
  let n := u v
  have eq : u = duration P n := by
    funext j; unfold duration; split
    · exact width.shared rfl j (by assumption) v e
    exact width.off _ (by assumption)
  have l := width.legal all independent
  have s (w : W) (p : w ∈ P) (g : ℤ) (r : B.AtGap S w g) : 2*(n : ℤ) ≤ g :=
    by unfold n; rw [← width.shared rfl w p v e]; exact width.safe _ p g r
  change SetUp _ _ _ (walk axis x (movers B S P) (2*n))
  rw [eq] at l ⊢
  exact a.raise axis l s

end SetUp
end
end FastLDMI.Distance
