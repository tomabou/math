import NR15.Frost.Shadow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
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

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}
open NR53.Phys.Uncut
variable {a₀ a₁ : Pile F} {d₀ : Mem ℕ} {f' : Mem Bool} {m₀ m₁ : Mid F}

structure Parallel (d₀ : Mem ℕ) (z z' : Cabinet F) : Prop where
  front : z.1 = z'.1
  dark : ∀ i, Shade (d₀ i) (z.2 i) (z'.2 i)

structure Alike (d₀ : Mem ℕ) (m₀ m₁ : Mid F) : Prop where
  entry : m₀.1 = m₁.1
  flag : ∀ i, (m₀.2 i).1 = (m₁.2 i).1
  dark : ∀ i, Shade (d₀ i) (m₀.2 i).2 (m₁.2 i).2

theorem Shade.install_same (a' : Shade d a₀ a₁) (f : Mem Bool) (X : Front.Data F)
    (Z : MapData F) (l i : ℕ) :
    (install f X Z l i a₀).1 = (install f X Z l i a₁).1 ∧
    Shade d (install f X Z l i a₀).2 (install f X Z l i a₁).2 := by
  simp only [install,← a'.length]
  split
  · split
    · exact ⟨rfl,a'.push ..⟩
    · exact ⟨rfl,a'.resize _⟩
  split
  · exact ⟨rfl,a'⟩
  exact ⟨rfl,a'.resize _⟩

theorem Parallel.arm (u : Parallel d₀ z z') : armed z = armed z' := by
  have f (i) (t) : limitOf t (z.2 i) = limitOf t (z'.2 i) := by
    unfold limitOf
    rw [(u.dark i).length]
  simp only [armed,u.front,f]

theorem Parallel.climb_same (u : Parallel d₀ z z') : Alike d₀ (climb z) (climb z') := by
  have h (i) :
      ((climb z).2 i).1 = ((climb z').2 i).1 ∧
      Shade (d₀ i) ((climb z).2 i).2 ((climb z').2 i).2 := by
    simp only [Front.climb,shiftAll,u.arm,u.front,tab]
    split
    · exact (u.dark i).install_same .. 
    exact ⟨rfl,rfl,fun _ _ _ => rfl⟩
  exact ⟨by simp only [Front.climb,shiftAll,u.arm,u.front],fun i => (h i).1,fun i => (h i).2⟩



end NR15.Frost
