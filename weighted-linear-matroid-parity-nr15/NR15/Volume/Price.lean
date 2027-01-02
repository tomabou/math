import NR15.Volume.Limit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}


def Fits (p : Scale) (u l : ℕ) := l ≤ 2*p.1.2 ∨ (u ≤ p.2.1 ∧ l ≤ p.1.1)

theorem covers (q : Fits p u l) (i : Fin n) (z : i ∈ Rim.front n u) :
    l ≤ value p i.val := by
  have w := (mem_filter.mp z).2
  unfold Mouth.value
  rcases q with a|⟨a,e⟩ <;> split <;> omega

theorem amount_le (q : Fits p u l) (g : Fin n → ℕ) :
    Rim.amount u g * l ≤ weigh p g := by
  rw [Rim.amount,mul_comm,mul_sum]
  exact le_trans (sum_le_sum fun i v => Nat.mul_le_mul_right (g i) (covers q i v))
    (sum_le_sum_of_subset (subset_univ _))

theorem marks_le (q : Fits p u l) (z : Trail a b L) :
    Rim.marks p u a b L * l ≤ fallen p L + lighter p L := by
  rw [Rim.marks,← eq_future z,add_mul]
  exact Nat.add_le_add ((amount_le q _).trans (width_le _ z))
    ((amount_le q _).trans (small_le _ z))

def people (u : ℕ) (g : Fin n → ℕ) := (Rim.front n u).filter fun i => 0 < g i

theorem people_le (q : Fits p u l) (g : Fin n → ℕ) :
    #(people u g) * l ≤ mass p (live g) := by
  rw [← smul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun i z => covers q i (mem_filter.mp z).1)
    (sum_le_sum_of_subset ?_)
  exact fun i z => Set.mem_toFinset.mpr (mem_filter.mp z).2

theorem count_le {w : Glass F} (q : Fits p u l) (z : Reads b g w) (v : u ≤ n) :
    Compact.count (Compact.index w u) * l ≤ l + mass p (live g) := by
  refine (Nat.mul_le_mul_right _ (Compact.amount z v)).trans ?_
  rw [add_mul,one_mul]
  exact Nat.add_le_add_left (people_le q g) _


end NR15.Volume
