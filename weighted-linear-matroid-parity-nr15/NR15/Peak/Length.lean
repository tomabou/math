import NR15.Pursuit.Train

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
variable {src : Meter.Source F n} {book : Mem Bank.Page} {S E : Set (Fin n)}

theorem duration (w : Meter.Step src a₁ a₀ P₁ i) (b : j ∈ Slope.cell a₁ i) :
    Repair.length (a₁.pile j) = Repair.length (a₀.pile j) + (a₁.pile (a₁.owner i)).1 := by
  obtain ⟨r,v,_,e⟩ := w.slot.actual
  have l : j ∈ Bank.area r := e ▸ b
  obtain ⟨_,y,_⟩ := w.state.forest
  rw [v.divided.length,(drop_open v.divided j (Nat.ne_of_gt l)).1,y.top_size j,
    show a₁.owner j = a₁.owner i from b,Nat.add_comm]

theorem exact_duration (w : Pursuit.Train src S book d a₁ a₀ i E k t) (b : j ∈ E) :
    Repair.length (a₁.pile j) = Repair.length (a₀.pile j) + t := by
  induction w with
  | one _ _ u => exact duration u b
  | more s l u v ih =>
    have m := Pursuit.close s l u v.first (v.path.support b)
    rw [duration u m,ih b,Nat.add_assoc]

theorem bound_duration (w : Chain.Path χ book d k R a₁ a₀ S E t) (j : Fin n) :
    Repair.length (a₁.pile j) ≤ Repair.length (a₀.pile j) + t := by
  induction w with
  | single e =>
    obtain ⟨_,v,_⟩ := e.actual
    rw [v.divided.length,e.time,Nat.add_comm]
    exact Nat.add_le_add_left (v.hour _) _
  | cons e _ _ ih =>
    obtain ⟨_,v,_⟩ := e.actual
    rw [v.divided.length,e.time]
    have := v.hour j
    omega


end NR15.Peak
