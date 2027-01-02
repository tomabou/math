import NR15.Recursive.Run

/-! Exact integer decoding of marked response prices. Rounding is
upwards, including below zero. The division only uses natural quotient
and sign tests already in the original instruction set. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Recursive
open NR53 Finset

def divisor (r : ℕ) := 8*(r+1)

def up (r : ℕ) (v : ℤ) : ℤ :=
  if 0 ≤ v then (↑((v + ((divisor r:ℤ)-1)).toNat / divisor r):ℤ)
  else 0 - (↑((-v).toNat / divisor r):ℤ)

theorem fixed_up {F X : Type} [Field F] [DecidableEq F] {r : X → ℕ} {v : X → ℤ}
    (hr : Fixed F r) (hv : Fixed F v) :
    Fixed F (fun x => up (r x) (v x)) := by
  have d := (Fixed.num 8).times (hr.inc (.num 1))
  have t := (Fixed.int 0).le hv
  have a := ((hv.plus ((d.scale (.int 1)).minus (.int 1))).clip.quot d).scale (.int 1)
  have b := (Fixed.int 0).minus ((((Fixed.int 0).minus hv).clip.quot d).scale (.int 1))
  exact (Fixed.by_test t a b).congr (by intro x; simp [up,divisor])

theorem up_le_iff {r : ℕ} {v k : ℤ} : up r v ≤ k ↔ v ≤ k*divisor r := by
  have d : 0 < (divisor r:ℤ) := by unfold divisor; positivity
  unfold up
  split
  next h =>
    rw [Int.natCast_ediv,Int.toNat_of_nonneg (by omega),← Int.lt_add_one_iff,
      Int.ediv_lt_iff_lt_mul d,add_mul,one_mul]
    omega
  next h =>
    rw [Int.natCast_ediv,Int.toNat_of_nonneg (by omega)]
    have e := Int.le_ediv_iff_mul_le (a := -k) (b := -v) d
    rw [neg_mul] at e
    omega

theorem up_mono (r : ℕ) : Monotone (up r) := by
  intro x y h
  exact up_le_iff.mpr (h.trans (up_le_iff.mp le_rfl))

theorem up_exact {r : ℕ} {a v : ℤ}
    (lo : (a-1)*divisor r < v) (hi : v ≤ a*divisor r) : up r v = a := by
  have h := up_le_iff.mpr hi
  have n : ¬ up r v ≤ a-1 := fun w => lo.not_ge (up_le_iff.mp w)
  omega

theorem scaled_exact {ι : Type} {r : ℕ} (w : ι → ℤ) (z : ι → Bool)
    (J : Finset ι) (h : J.card ≤ r) :
    up r (2*cost (workCost (scaled r w) z) J) = cost w J := by
  have a := mark_bounds z J
  have b : cost (mark z) J ≤ r := a.2.trans (by exact_mod_cast h)
  rw [work_formula,cost_scaled]
  apply up_exact <;> unfold divisor <;> push_cast <;> linarith only [a.1,b]

def decoded (r : ℕ) (base eta : ℤ) := up r (2*base+eta)

theorem decoded_mono (r : ℕ) (base : ℤ) : Monotone (decoded r base) :=
  fun _ _ h => up_mono _ (add_le_add_right h _)

theorem decoded_exact {ι : Type} {r : ℕ} (w : ι → ℤ) (z : ι → Bool)
    (B J : Finset ι) (h : J.card ≤ r) :
    let a := workCost (scaled r w) z
    decoded r (cost a B) (2*(cost a J-cost a B)) = cost w J := by
  intro a
  unfold decoded
  rw [show 2*cost a B+2*(cost a J-cost a B) = 2*cost a J by ring]
  exact scaled_exact w z J h

theorem fixed_decoded {F X : Type} [Field F] [DecidableEq F]
    {r : X → ℕ} {v b : X → ℤ}
    (hr : Fixed F r) (hb : Fixed F b) (hv : Fixed F v) :
    Fixed F (fun x => decoded (r x) (b x) (v x)) := by
  exact (fixed_up hr (((Fixed.num 2).scale hb).plus hv)).congr
    (by intro i; simp [decoded])

end NR15.Recursive
