import FastLDMI.Numeric.Dispatch.Driver
import FastLDMI.Audit.Signed.Motion

/-!
# Integer scale of one numerical digit

All fields of Limits are proof parameters. In particular, none of the
bounds, absolute values or maxima below are actions of the algorithm.
The bounds refer to the actual digit size, incoming signed prefix weights,
incoming duals and total incoming edge length.
-/

open Finset LDMI
namespace FastLDMI.Audit.Dual

open Scaling Numeric Numeric.Dispatch Signed

structure Limits where
  n : ℕ
  weight : ℕ
  dual : ℕ
  length : ℕ

def Limits.rounds (l : Limits) := Scaling.quota l.n

def Limits.unit (l : Limits) : ℤ :=
  4 * (l.weight + (base l.rounds : ℤ) + l.rounds)

def Limits.mass (l : Limits) : ℤ := (l.n : ℤ) * l.unit

def Limits.top (l : Limits) : ℤ :=
  2 * l.mass + 2 * (l.dual : ℤ) + l.length

theorem Limits.unit_nonneg (l : Limits) : 0 ≤ l.unit := by unfold unit; omega
theorem Limits.mass_nonneg (l : Limits) : 0 ≤ l.mass :=
  mul_nonneg (by omega) l.unit_nonneg
theorem Limits.top_ge (l : Limits) : (l.dual : ℤ) ≤ l.top := by
  have := l.mass_nonneg
  unfold top
  omega

variable {T I K V : Type} {x y : Snapshot T I} {l : Limits} {b : I → ℤ}
    {k j : ℕ}

/-- Maximum mark displacement after at most k restarts. -/
def Band (l : Limits) (k : ℕ) (x : Snapshot T I) : Prop :=
  ∀ i, |x.z i - (base l.rounds : ℤ)| ≤ k

theorem Band.mono (h : Band l k x) (le : k ≤ j) : Band l j x :=
  fun i => (h i).trans (by omega)

theorem Band.copy (h : Band l k x) (eq : y.z = x.z) : Band l k y := by
  intro i
  rw [eq]
  exact h i

theorem Band.after [DecidableEq T] [DecidableEq I] {q : Bill}
    (h : Band l k x) (fresh : ∀ i, (x.marks i).seen = none)
    (step : Snapshot.Interval b x y q) : Band l (k+1) y := by
  intro i
  have u := abs_le.mp (h i)
  have := step.displacement fresh i
  exact abs_le.mpr (by constructor <;> omega)

structure DataBound (l : Limits) (b : I → ℤ) [Fintype I] : Prop where
  width : Fintype.card I ≤ l.n
  weight : Box b l.weight

variable [Fintype I]

theorem Band.cells (h : Band l l.rounds x) (q : DataBound l b) :
    Box (marked b x.z) l.unit := by
  intro i
  have p := abs_le.mp (h i)
  have w := abs_le.mp (q.weight i)
  unfold marked price Limits.unit
  exact abs_le.mpr (by constructor <;> omega)

theorem subtotal {f : I → ℤ} (g : Box f l.unit) (w : Fintype.card I ≤ l.n)
    (u : Finset I) : |total f u| ≤ l.mass := by
  have a := sum_le_sum (s:=u) (f:=fun _ => -l.unit) (g:=f)
    (fun i _ => (abs_le.mp (g i)).1)
  have c := sum_le_sum (s:=u) (f:=f) (g:=fun _ => l.unit)
    (fun i _ => (abs_le.mp (g i)).2)
  rw [sum_const,nsmul_eq_mul,mul_neg] at a
  rw [sum_const,nsmul_eq_mul] at c
  have le : (u.card : ℤ) ≤ l.n := by exact_mod_cast (card_le_univ u).trans w
  exact (abs_le.mpr ⟨a,c⟩).trans (mul_le_mul_of_nonneg_right le l.unit_nonneg)

theorem Band.cost (h : Band l l.rounds x) (q : DataBound l b) (d : Finset I) :
    |x.cost b d| ≤ l.mass :=
  subtotal (h.cells q) q.width _

theorem Band.fee [Fintype T] [Field K] [DecidableEq T] [DecidableEq V] [DecidableEq I]
    {A : Mat (Axes T I) K} {B : Tree T V} {f : Face T I K}
    (h : Band l l.rounds (f.snap B)) (q : DataBound l b) (v : Valid A b B f) :
    Box f.chart.fee l.unit := by
  intro i
  have cell : |marked b (fun j => (f.marks j).z) i| ≤ l.unit := h.cells q i
  rw [show f.chart.fee = _ from v.signs,change]
  split
  · rw [abs_neg]
    exact cell
  · exact cell

end FastLDMI.Audit.Dual
