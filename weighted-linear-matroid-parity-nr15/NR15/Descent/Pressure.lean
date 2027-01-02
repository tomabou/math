import NR15.Descent.Route

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Descent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}


def dyadic (a : ℕ) := if a = 0 then 0 else Nat.log 2 (a^3)+1

theorem dyadic_mono {a b : ℕ} (v : a ≤ b) : dyadic a ≤ dyadic b := by
  unfold dyadic
  split
  · exact Nat.zero_le _
  next h =>
    rw [ite_eq_right (show b ≠ 0 by omega)]
    exact Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_left v _)) _

theorem dyadic_drop {a b : ℕ} (w : 0 < b) (v : 4*a ≤ 3*b) :
    dyadic a + 1 ≤ dyadic b := by
  unfold dyadic
  rw [ite_eq_right w.ne']
  split
  · omega
  next h =>
    have l := Nat.pow_le_pow_left v 3
    rw [Nat.mul_pow,Nat.mul_pow] at l
    norm_num at l
    have e : a^3*2 ≤ b^3 := by omega
    have j := Nat.log_mono_right (b:=2) e
    rw [Nat.log_mul_base (by decide) (by positivity)] at j
    omega

theorem dyadic_le (a : ℕ) : dyadic a ≤ 3*(logFactor a+1) := by
  unfold dyadic logFactor
  split
  · exact Nat.zero_le _
  next h =>
    have e := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a+2)
    have l := Nat.log_lt_of_lt_pow (b:=2) (show a^3 ≠ 0 by positivity)
      (x:=(Nat.log 2 (a+2)+1)*3)
      (by rw [pow_mul];exact Nat.pow_lt_pow_left (by omega) (by decide))
    omega

def active (x : Source F n) (a : Bank.Old F n) (j : Fin n) :=
  ∃ i, Hot x.scale x.hit a i ∧ j ∈ cell a i

def pressure (x : Source F n) (a : Bank.Old F n) (j : Fin n) :=
  if active x a j then Mouth.mass x.scale (cell a j) else 0

def credit (x : Source F n) (a : Bank.Old F n) :=
  ∑ j : Fin n, Mouth.value x.scale j.val * dyadic (pressure x a j)

theorem cell_same (h : j ∈ cell a i) : cell a j = cell a i := by
  change a.owner j = a.owner i at h
  ext b
  change a.owner b = a.owner j ↔ a.owner b = a.owner i
  rw [h]

theorem potential (x : Source F n) (a : Bank.Old F n) :
    credit x a ≤ Mouth.mass x.scale (Set.univ : Set (Fin n)) *
      (3*(logFactor (Mouth.mass x.scale (Set.univ : Set (Fin n)))+1)) := by
  unfold credit
  have h (S : Set (Fin n)) (e : S = Set.univ) : S.toFinset = Finset.univ := by
    ext
    rw [Set.mem_toFinset,e]
    simp
  conv => rhs;lhs;rw [Mouth.mass,h _ rfl]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ((dyadic_mono ?_).trans (dyadic_le _))
  unfold pressure
  split
  · exact Mouth.monotone (Set.subset_univ _)
  exact Nat.zero_le _


end NR15.Descent
