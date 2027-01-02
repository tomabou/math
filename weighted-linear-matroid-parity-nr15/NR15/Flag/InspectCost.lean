import NR15.Flag.InspectRates

/-! Uniform payment for a complete collection of bounded-size owners.
The new marks, exposure cap and old panel dimensions are all runtime data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Inspect
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut NR53.Front
open NR53.Substitute.Pool NR53.Ordinary NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR53.Branched.Rescan.Renew
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {t : Digit.Stage F} {s : Digit.Frame F} {u : Mem Bool}
  {V : Selection t.pairs} {k n h : ℕ} {δ : ℝ}
  {solver : Sparse.Input F → Sparse.Stage F} {issuer : Issuer F}

variable {q : ℕ}

def due (h n k : ℕ) :=
  ((5000*n*(h*h+(k+1)^3)*(logFactor (200*n))^8:ℕ):ℝ)
def price (δ : ℝ) (h n q k : ℕ) := max (Renew.bill δ h n q) (due h n k)

theorem weighted {w n : ℕ} (k : ℕ) (v : w ≤ 200*n) (y : Observed.allot w ≤ 200*n) :
    Review.weight 6 w k ≤ 4*((k:ℝ)+1)^3*(logFactor (200*n):ℝ)^8 := by
  have z : (logFactor w:ℝ)+1 ≤ 2*(logFactor (200*n):ℝ) := by
    have := logFactor_pos (200*n)
    have := logFactor_mono v
    exact_mod_cast (by omega : logFactor w + 1 ≤ 2 * logFactor (200*n))
  unfold Review.weight
  calc
    _ ≤ ((k:ℝ)+1)^3*(2*(logFactor (200*n):ℝ))^2*(logFactor (200*n):ℝ)^6 := by
      gcongr
      exact logFactor_mono y
    _ = _ := by ring

theorem batch {w r p : ℕ} (a : 0 < h) (u : h*h ≤ n) (l : w ≤ 2*n)
    (x : r ≤ 2*(h*h)) (m : p ≤ n) (k : ℕ) :
    Review.cost 6 w r k + (p:ℝ) ≤ due h n k := by
  have b := Nat.mul_pos a a
  have j : (w:ℝ)+1 ≤ 3*n := by exact_mod_cast (by omega : w+1 ≤ 3*n)
  have t : (r:ℝ)+1 ≤ 3*(h*h) := by exact_mod_cast (by omega : r+1 ≤ 3*(h*h))
  have c : 1 ≤ (logFactor (200*n):ℝ)^8 :=
    one_le_pow₀ (by exact_mod_cast logFactor_pos (200*n))
  have d := weighted (n:=n) k (w:=w) (by omega) (by unfold Observed.allot;omega)
  have e : (1:ℝ) ≤ h*h := by exact_mod_cast b
  unfold Review.cost due
  push_cast
  have f : 0 ≤ Review.weight 6 w k := Review.weight_nonneg ..
  calc
    _ ≤ 220*(3*n)*(3*(h*h)) +
        2*(3*n)*(4*((k:ℝ)+1)^3*(logFactor (200*n):ℝ)^8) + n := by gcongr
    _ ≤ 220*(3*(n:ℝ))*(3*(h*h))*(logFactor (200*n):ℝ)^8 +
        2*(3*n)*(4*((k:ℝ)+1)^3*(logFactor (200*n):ℝ)^8) + n*(h*h)*(logFactor (200*n):ℝ)^8 := by
      exact add_le_add (add_le_add_left (le_mul_of_one_le_right (by positivity) c) _) ((le_mul_of_one_le_right (by positivity) e).trans
        (le_mul_of_one_le_right (by positivity) c))
    _ ≤ _ := by
      rw [← sub_nonneg]
      ring_nf
      positivity


local notation "B" => setup t s u k
variable (a : Allowed t s u k V) (r : t.rows ≤ h*h) (p : t.pairs+h*h ≤ n)
include a r p

theorem Allowed.charge : (B).charge 6 ≤ due h n k := by
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro e;rw [e] at r;have := t.bounds;omega)
  have sz : Digit.width s ≤ 2*(t.pairs+t.rows) := a.ready.initial.span
  have j : Digit.height s ≤ 2*t.rows := a.ready.initial.rows
  exact batch hh (by omega) (w:=Digit.width s) (by omega) (r:=Digit.height s) (by omega)
    (p:=t.pairs) (by omega) k

theorem Allowed.delay : (B).delay ≤ logFactor (200*n) := by
  have hh : 0 < h*h := by have := t.bounds; omega
  have sz : Digit.width s ≤ 2*(t.pairs+t.rows) := a.ready.initial.span
  exact logFactor_mono (show Observed.allot (Digit.width s) ≤ 200*n by
    unfold Observed.allot; omega)

theorem Allowed.short_read (j : Issuer F) (g : Solves solver) :
    logFactor ((B).done solver).2.2.1.1 ≤ logFactor (200*n) := by
  have y : Digit.height s ≤ 2*t.rows := a.ready.initial.rows
  have x := (a.posted j g).pages
  exact logFactor_mono (x.trans (by omega))

end NR15.Flag.Inspect
