import NR15.Peak.Frame

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Peak

open NR15.Ridge
open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a b c : Deck F n} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}
variable {δ μ : Fin n → ℕ}
open Classical
variable {w : Look A z P}
variable {L₁ L₂ : List (Stroke F n)} {r₀ : Stroke F n}
variable {π ρ σ γ : Fin n → ℤ} {χ : Fin n → Bool}
open NR15.Crown NR15.Handoff
variable {goal : Target F X n} {a₀ a₁ a₂ : Bank.Old F n} {b₀ b₁ b₂ : Bank.New F n}
  {P₁ : Bank.Page} {m₁ m₂ : Mem ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}
local notation "cost" => fun (y : Cabinet F) => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst y))))
variable {m₀ : Mem ℕ} {src : Meter.Source F n} {book : Mem Bank.Page} {S E : Set (Fin n)}

theorem cheaper (u : Common src goal C)
    (q : Sameness.leaf (Meter.system a₁) a₁.price = leafPrice n src.start) (j : Fin n) :
    Sameness.slack (Sameness.leaf (Meter.system a₁) a₁.price) goal.init
      (Phys.Reader.part a₁.owner (a₁.owner j)) ≤ credit src a₁ j := by
  rw [q,Sameness.slack,credit,Reach.count]
  apply Int.mul_le_mul_of_nonneg_left _ (by decide : 0 ≤ (8:ℤ))
  apply Int.ofNat_le.mpr
  apply Finset.card_le_card
  intro x v
  obtain ⟨a,b⟩ := Finset.mem_filter.mp v
  exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (u.hits _ b),Set.mem_toFinset.mp a⟩

theorem child (w : Bank.Release r a₁ a₀ P₁ o) (src : Meter.Source F n) (j : Fin n) :
    credit src a₀ j ≤ credit src a₁ j := by
  unfold credit
  have e : Slope.cell a₀ j ⊆ Slope.cell a₁ j := by
    unfold Slope.cell Slope.bundle
    rw [w.first,w.next]
    exact fun _ h => r.sub _ _ h
  have h := Reach.count_mono src e
  omega


end NR15.Peak
