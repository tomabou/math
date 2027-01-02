import NR15.Peak.Basis
import NR15.Peak.Cost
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
variable {W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {U₀ U₁ : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem vertex [NeZero n] [Fintype X] (d : Common src goal C)
    (y : Start src goal a₁)
    (w : Bank.Release r a₁ a₀ P₁ o)
    (m : Match src goal C a₁ b₁ M N)
    (t : Tolls goal.task (leafPrice n b₁.state))
    (b : ¬ (j = r.top j ∨ r.hours j = 0))
    (h : b₁.change⁻¹ j i ≠ 0) :
    (cost b₁.state) i ≤ a₁.price j + credit src a₁ j := by
  have t₀ : (Meter.system a₁).pin j = a₁.owner j := rfl
  have o : 0 < (a₁.pile (a₁.owner j)).1 := by
    have g := m
    unfold Match at g
    rw [← show (a₁.pile j).1 = (a₁.pile (a₁.owner j)).1 from g.old.top_size j,← (drop_open w.divided j (fun e => b (.inr e))).1]
    exact Nat.pos_of_ne_zero (fun e => b (.inr e))
  have ne : j ≠ a₁.owner j := by rw [w.first];exact fun e => b (.inl e)
  have v : ∀ k, goal.init k ≤ Sameness.leaf (Meter.system a₁) a₁.price k + 8 := by
    rw [y.price]
    exact d.near
  unfold Match at m
  rw [d.root,d.bits] at m
  exact (Sameness.vertex m d.toll t v t₀ o ne h).trans (add_le_add_right (cheaper d y.price j) _)


end NR15.Peak
