import NR15.Digit.Goal
import NR15.Cost.Total

/-!
A digit on any represented parity-basis problem with a previous certificate.
This interface includes the auxiliary instances needed by recursion.
Only the pair (current input, old carry) is observable. The previous
integer charges are proof parameters.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Digit
open NR53 NR53.Phase Finset
variable {F : Type} [Field F] [DecidableEq F] {ε σ : ℝ}

structure Stage (F : Type) [Field F] [DecidableEq F] where
  x : Input F
  a : Carry F
  previous : Fin x.pairs → ℤ
  pos : 0 < x.rows
  stamp : Stamp x.matrix previous (x.decode a.1) (physical x a) (prices x a)
  compact : Compact x.matrix previous (x.decode a.1) (physical x a) (prices x a)
  length : (prices x a).live.card = a.2.2.2.1
  lo : ∀ i, 2*previous i ≤ 4*x.weight i
  hi : ∀ i, 4*x.weight i ≤ 2*previous i + 12

def ofTrial (t : Phase.Trial F) : Stage F where
  x := t.x
  a := t.a
  pos := t.pos
  previous := old t.j t.a
  stamp := t.valid
  compact := t.recorded.1
  length := t.recorded.2
  lo := fun i => (next_gap t.j t.a i).1
  hi := fun i => (next_gap t.j t.a i).2

def rate (σ : ℝ) (d r p : ℕ) := (r:ℝ)^σ * p * (logFactor (p+r):ℝ)^d

def lag (k r p : ℕ) := logFactor (p+r)^k

namespace Stage
variable (t : Stage F)
def input := (t.x,t.a)
def size := t.x.rows + t.x.pairs
def bill (σ : ℝ) (d : ℕ) := rate σ d t.x.rows t.x.pairs
def limit (k : ℕ) := lag k t.x.rows t.x.pairs
def charge := Extra.pay (extra t.a) t.x.weight
def comparison := Extra.encode (t.x.decode t.a.1) (univ : Selection (extra t.a))
def first := Stamp.entry (p:=t.x.pairs) (prices t.x t.a) (t.a.2.2.2.1+1)
def rows := t.x.rows+extra t.a+extra t.a
def pairs := t.x.pairs+extra t.a
def array : Input F := ((t.rows,t.pairs),t.a.2.2.1.2,
  tab 0 t.pairs (fun i => if i < t.x.pairs then 4*t.x.2.2 i else 0))
def task := (t.array,t.a.2.2.2)

theorem nonempty : 0 < t.x.pairs := by
  have := t.stamp.basis.2
  have := card_le_univ (t.x.decode t.a.1)
  rw [Fintype.card_fin] at this
  have := t.pos
  omega

theorem bounds :
    t.x.rows ≤ 2*t.x.pairs ∧ 0 < t.rows ∧ t.rows ≤ 6*t.x.rows ∧
    0 < t.pairs ∧ t.pairs ≤ 6*t.x.pairs ∧ t.a.2.2.2.1+1 ≤ 2*t.rows := by
  have a := t.stamp.basis.2
  have b := card_le_univ (t.x.decode t.a.1)
  rw [Fintype.card_fin] at b
  have c := t.stamp.small
  have d := t.compact.height t.pos
  rw [t.length] at d
  have := t.pos
  unfold rows pairs
  omega

private theorem first_amount {p h : ℕ} (w : Fin p → ℤ) (i : Fin (p+h)) :
    markedCost (Extra.pay h w) ∅ i = 4*Extra.pay h w i := by
  simp [markedCost,workCost,mark]

theorem work : t.array.weight = markedCost t.charge ∅ := by
  funext i
  have b : i.val < t.pairs := i.isLt
  change tab 0 t.pairs (fun j => if j < t.x.pairs then 4*t.x.2.2 j else 0) i.val =
    markedCost (Extra.pay (extra t.a) t.x.weight) ∅ i
  rw [tab_in _ _ b]
  refine Eq.trans ?_ (first_amount (h:=extra t.a) t.x.weight i).symm
  unfold Extra.pay
  split <;> simp [Input.weight]

theorem weak : Weak t.array.matrix t.array.weight t.first.dual := by
  rw [work]
  apply t.stamp.weak.mono
  intro i
  unfold charge
  rw [first_amount]
  unfold Extra.pay
  split <;> [apply t.lo; simp]

theorem prepared : Snapshot.Prepared t.array.matrix t.charge t.first :=
  ⟨t.stamp.feasible _ t.lo,t.compact.coherent,t.compact.nest,congrArg (·+1) t.length |>.le⟩

theorem full : Completed t.array.matrix t.comparison ∅ := t.stamp.complete

theorem gap : 4*cost t.charge t.comparison ≤ t.first.amount t.charge + 12*(t.rows:ℤ) :=
  t.stamp.gap _ t.hi

theorem vertices : t.first.vertices ≤ 2*t.rows := t.bounds.2.2.2.2.2

theorem budget (h : 0 ≤ σ) (d : ℕ) : 1 ≤ t.bill σ d := by
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by exact_mod_cast t.pos) h)
      (by exact_mod_cast t.nonempty)) (one_le_pow₀ (by exact_mod_cast logFactor_pos _))

theorem total {Y : Snapshot t.rows t.pairs t.a.2.2.2.1} {b : Counts} {l : List ℕ}
    (run : Cost.High t.array.matrix t.charge t.first Y b l) (d : ℕ) (μ : ℝ) :
    Cost.rates d μ t.rows l + Cost.marked μ t.rows b ≤
      135116 * Cost.oneScale (d+1) μ t.rows :=
  run.total t.bounds.2.1 t.full t.gap rfl t.vertices d μ

end Stage

/-- The bound parameter σ below is the full row exponent. -/
structure Passes (F : Type) [Field F] [DecidableEq F] (σ : ℝ) where
  degree : ℕ
  delay : ℕ
  next : Stage F → Carry F
  valid : ∀ t, Invariant t.x (next t) ∧ Recorded t.x (next t)
  cost : Paced F Stage.input next (fun t => t.bill σ degree) (fun t => t.limit delay)

end NR15.Digit
