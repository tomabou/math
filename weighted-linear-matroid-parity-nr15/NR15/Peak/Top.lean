import NR15.Peak.Basis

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

theorem top [NeZero n] [Fintype X] (d : Common src goal C)
    (w : Bank.Release r a₁ a₀ P₁ o) (s : r.side = goal.color)
    (m : Bank.Outcome goal r a₁ a₀ b₀ P₁ K M N G z v v' l₀ L₁)
    (a : Roots src.root a₁.owner goal.color a₁.price a₁.pile a₁.matrix W)
    (q : Fit src goal C a₀ b₀) :
    Match src goal C a₁ (Bank.newAt b₀ G r z) W N := by
  have k := m.value
  subst K
  have y := m.before.close w.divided s m.settled m.carries m.old
  have h := m.settled.parent
  rw [← w.first,← w.money] at y
  rw [← w.first] at h
  exact join d a y h (pulls d w s m a q)


end NR15.Peak
