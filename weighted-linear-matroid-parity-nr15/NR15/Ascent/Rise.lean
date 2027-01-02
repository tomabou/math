import NR15.Ascent.Round

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ascent

open NR53 NR53.Front NR53.Phys NR53.Repair NR15.Slope NR15.Meter NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n H N k d t R i₀ j₀ l b : ℕ}
  {i j r : Fin n} {x : Source F n} {S E U V : Set (Fin n)}
  {a a₀ a₁ a₂ : Bank.Old F n} {y y₀ y₁ : Panel F} {m f : Mem Bool}
  {p : Mouth.Scale} {book book' : Mem Bank.Page}
  {ι : Type*} {T : ι → ℝ}
open NR15.Pursuit
variable {A : Mem Chain.Strip} {B : Mem Chain.Strip}

open NR53.Wedge NR15.Bank NR15.Ridge NR15.Descent NR15.Handoff
variable {X : Type} {g : Actual.Middle.Target F X n}
  {b₀ b₁ b₂ : Bank.New F n} {s : Chain.Strip} {m₀ m₁ m₂ : Mem ℕ}
  {G G₁ G₂ : Matrix (Fin n) (Fin n) F} {L L₁ L₂ L₃ : List (Stroke F n)}
  {o h J Q w u l₀ w₀ z₀ z₁ j₁ j₂ t₁ t₂ : ℕ} {δ c₀ c₁ c₂ : ℝ}
  {κ : Spin.Archive F (Fin n)} {Z : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
  {D D₀ D₁ D₂ : Chain.Desk F} {χ : Fin n → Bool}
variable {z z' : List (Fin n) → ℕ}

/-- z is an accounting function. It can be evaluated on labels chosen after the run. -/
inductive Rise (x : Source F n) (g : Actual.Middle.Target F X n) (A : Mem Chain.Strip) :
    ℕ → Old F n → Old F n → ℕ → ℕ → New F n → New F n → List (Stroke F n) →
      ℕ → ℕ → (List (Fin n) → ℕ) → Prop
  | nil {a : Old F n} {b : New F n} {d : ℕ} (e : x.State a) (l : finished x a)
      (f : Good g a b) :
      Rise x g A d a a 0 0 b b [] 0 0 (fun _ => 0)
  | cons {d k t b j u w : ℕ} {a a₁ a₀ : Old F n} {i : Fin n}
      {b₀ b₁ b₂ : New F n} {L₁ L₂ : List (Stroke F n)} {z : List (Fin n) → ℕ}
      (r : Rise x g A (d+1) a₁ a₀ k t b₀ b₁ L₁ j w z)
      (q : Round x g (A d) a a₁ i b b₁ b₂ L₂ u) :
      Rise x g A d a a₀ (k+1) (b+t) b₀ b₂ (L₁++L₂)
        (j+u) (w+low x.scale (cell a i) L₂) (fun Z => z Z + missing x.scale (cell a i) Z L₂)

namespace Rise
variable (v : Rise x g A d a a₀ k t b₀ b₁ L u w z)
include v

theorem route : Route x A d a a₀ k t := by
  induction v with
  | nil e l => exact .nil e l
  | cons _ q ih => exact .cons q.plan ih

theorem start : Good g a₀ b₀ := by
  induction v with
  | nil _ _ f => exact f
  | cons _ _ ih => exact ih

theorem top : Good g a b₁ := by
  cases v with
  | nil _ _ f => exact f
  | cons _ q => exact q.top

theorem backwards (e : Volume.End κ (deck n b₁.state) c L₃ g.color (leafPrice n b₁.state) σ) :
    Volume.End κ (deck n b₀.state) c (L++L₃) g.color (leafPrice n b₀.state) σ := by
  induction v generalizing L₃ with
  | nil => exact e
  | cons _ q ih =>
    rw [List.append_assoc]
    exact ih ⟨q.course.chain e.course,e.final,e.table⟩

omit v in
theorem make (r : Route x A d a a₀ k t) (f : x.color = g.color) (q : Good g a₀ b₀) :
    ∃ b₁ L u w z, Rise x g A d a a₀ k t b₀ b₁ L u w z := by
  induction r with
  | nil h l => exact ⟨_,_,_,_,_,.nil h l q⟩
  | cons e _ ih =>
    obtain ⟨_,_,_,_,_,j⟩ := ih q
    obtain ⟨_,_,_,s⟩ := Round.make e f j.top
    exact ⟨_,_,_,_,_,.cons j s⟩
end Rise


end NR15.Ascent
