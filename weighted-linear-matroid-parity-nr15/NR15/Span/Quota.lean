import NR15.Span.Process

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reach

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
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}
variable {zs : List (Cabinet F)} {v : Grid F} {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) F}
open NR15.Bank
variable {X : Type} {g₀ : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
  {pg : Bank.Page} {o : ℕ} {b₀ b₁ b₂ : Bank.New F n} {m₀ : Mem ℕ}
  {u₀ u₁ u₂ : Bank.Old F n} {v' : Grid F} {J : Matrix (Fin n) (Fin n) F}
  {M O : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {x : Meter.Source F n} {book : Mem Bank.Page} {k₁ k₂ t₁ t₂ d₁ d₂ j₀ j₁ j₂ j₃ : ℕ}
  {g₁ : Mem ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}
variable {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}
  {fee : ℕ}
open NR15.Balance
variable {Z : List (Fin n)}

def marks (x : Meter.Source F n) (S : Set (Fin n)) :=
  x.hit.toFinset.filter (fun j => j ∈ S)
def count (x : Meter.Source F n) (S : Set (Fin n)) := (marks x S).card
def reserve (x : Meter.Source F n) (u : Bank.Old F n) :=
  ∑ j ∈ x.hit.toFinset, dyadic (pressure x u j)

theorem count_mono (x : Meter.Source F n) (h : S ⊆ U) : count x S ≤ count x U := by
  apply Finset.card_le_card
  intro j a
  obtain ⟨y,z⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨y,h z⟩

theorem count_pos (h : m ∈ x.hit) (e : m ∈ S) : 1 ≤ count x S :=
  Finset.card_pos.mpr ⟨m,mem_filter.mpr ⟨Set.mem_toFinset.mpr h,e⟩⟩

theorem decrease (q : Segment x u₁ u₀ i t s) :
    reserve x u₀ + count x (Slope.cell u₁ i) ≤ reserve x u₁ := by
  unfold reserve count marks
  have eq : (x.hit.toFinset.filter (fun j => j ∈ Slope.cell u₁ i)).card =
      ∑ j ∈ x.hit.toFinset, (if j ∈ Slope.cell u₁ i then 1 else 0) := by simp
  rw [eq,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split
  next h => exact q.inside h
  next h => rw [add_zero];exact dyadic_mono (q.outside h)

theorem initial (x : Meter.Source F n) (u : Bank.Old F n) :
    reserve x u ≤ x.hit.toFinset.card *
      (3*(logFactor (mass x.scale (Set.univ : Set (Fin n)))+1)) := by
  unfold reserve
  rw [← smul_eq_mul,← Finset.sum_const]
  refine sum_le_sum fun j _ => (dyadic_mono ?_).trans (dyadic_le _)
  unfold pressure
  split
  · exact Mouth.monotone (Set.subset_univ _)
  exact Nat.zero_le _

end NR15.Reach
