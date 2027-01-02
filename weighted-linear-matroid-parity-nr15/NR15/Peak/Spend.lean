import NR15.Peak.Receipt
import NR15.Peak.Distance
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

variable [NeZero n] [Fintype X] {s₁ : Chain.Strip} {A₀ : Mem Chain.Strip}
  {Z : List (Fin n)} {fee : ℕ} {miss : List (Fin n) → ℕ}

theorem round (h : Common src goal C)
    (r : Ascent.Round src goal s₁ a₁ a₀ i t b₀ b₁ L₁ l) (q : Fit src goal C a₀ b₀) :
    Fit src goal C a₁ b₁ := by
  obtain ⟨_,_,_,_,_,y,_,v⟩ := r.data
  obtain ⟨j,g,_⟩ := y.touches
  obtain ⟨_,u,_⟩ := y.live.forest
  rw [h.color] at u
  exact process h v ⟨⟨_,u⟩,y.live.prices⟩ g (exact_duration y g) q

theorem spend (h : Common src goal C)
    (r : Ascent.Rise src goal A₀ d a₁ a₀ k t b₀ b₁ L₁ l fee miss)
    (a : Reach.Cover src Z) (b : Fit src goal C a₀ b₀) :
    Fit src goal C a₁ b₁ ∧ 32 * Reach.reserve src a₀ + miss Z ≤ 32 * Reach.reserve src a₁ :=
  Reach.global r h.color.symm a b (fun v => round h v) Fit.distance


end NR15.Peak
