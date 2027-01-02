import NR15.Descent.Decay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Balance

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}


def val (p : Scale) (i : Fin n) := Mouth.value p i.val
def total (p : Scale) (x : Fin n → ℕ) := ∑ i, val p i*x i
def flag (S : Set (Fin n)) (i : Fin n) := if i ∈ S then 1 else 0
def part (g : Fin n → Fin n) (i : Fin n) := Slope.bundle g i
def size (p : Scale) (g : Fin n → Fin n) (i : Fin n) := mass p (part g i)
def thin (p : Scale) (S : Set (Fin n)) (g : Fin n → Fin n) :=
  {i ∈ S | 2*size p g i ≤ mass p S}
def loss (p : Scale) (S : Set (Fin n)) (g : Fin n → Fin n) := mass p (thin p S g)
def bonus (p : Scale) (g : Fin n → Fin n) := total p (fun i => dyadic (size p g i))

/-- Along a path only layers above the active threshold are charged. -/
def factor (p : Scale) (S : Set (Fin n)) :=
  if p.2.2 < mass p S then
    dyadic (mass p S - p.2.2) + dyadic (mass p (Set.univ : Set (Fin n))) + 1
  else 0

def potential (p : Scale) (a : Deck F n) := total p (Meter.value (factor p) a)
def top (p : Scale) (a : Deck F n) := bonus p a.pin

theorem total_flag (p : Scale) (S : Set (Fin n)) : total p (flag S) = mass p S := by
  have v : S.toFinset = Finset.univ.filter (fun i => i ∈ S) := by ext;simp
  simp only [total,Mouth.mass,v,Finset.sum_filter,flag,mul_ite,mul_one,mul_zero,val]

theorem total_plus (p : Scale) (x y : Fin n → ℕ) :
    total p (fun i => x i + y i) = total p x + total p y := by
  simp only [total,mul_add,sum_add_distrib]

theorem total_mul (p : Scale) (x : Fin n → ℕ) (k : ℕ) :
    total p (fun i => k*x i) = k*total p x := by
  unfold total
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => Nat.mul_left_comm .. 

theorem total_le (p : Scale) {x y : Fin n → ℕ} (e : ∀ i, x i ≤ y i) :
    total p x ≤ total p y := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (e i)

theorem top_le (p : Scale) (a : Deck F n) :
    top p a ≤ dyadic (mass p (Set.univ : Set (Fin n))) * mass p (Set.univ : Set (Fin n)) := by
  unfold top bonus
  conv => rhs; rhs; rw [← total_flag]
  rw [← total_mul]
  apply total_le
  intro i
  simp only [flag,Set.mem_univ,↓reduceIte,mul_one]
  exact dyadic_mono (Mouth.monotone (Set.subset_univ _))


end NR15.Balance
