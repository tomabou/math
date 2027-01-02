import NR15.Avenue.Owed

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Avenue

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}

variable {S U V : Set ℕ} {z z' : ℕ → Option ℤ} {Z : Finset ℕ} {off : ℕ → ℤ}


theorem Line.pay (q : Line κ b c L₂ χ ρ σ i (future b L₁) f X l r)
    (e : Trail a b L₁) (m₀ : Firm c χ) :
    reserve κ c σ X L₂ + appeal κ f b c L₂ i l r ≤ reserve κ c σ X (L₁++L₂) := by
  apply increase (after e q.course.trail) q.chain
  intro k p₀
  obtain ⟨d,v,rfl⟩ := mem_image.mp p₀
  have g₀ := q.live _ v
  obtain ⟨v₁,v₂⟩ := debt e q.course.trail g₀.2 g₀.1
  exact ⟨⟨i,f,_,q.row,v₁,rfl⟩,passed (i:=i) (d:=dest b c L₂ i d) (f:=f) q.course.trail m₀ q.row (q.carry g₀).1 v₂⟩

theorem Fate.pay (q : Fate κ b c L₂ χ ρ σ i (future b L₁) f)
    (e : Trail a b L₁) (r₀ : Firm b χ) (m₀ : Firm c χ)
    (u₀ : u ≤ future b L₁ i) (X : List (Fin n)) :
    reserve κ c σ X L₂ + extras κ f b c L₂ i X u ≤
      reserve κ c σ X (L₁++L₂) + lost b c L₂ i u + unmarked b X i u := by
  rw [extras,← add_assoc,← add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_right ((q.line r₀ u₀ X).pay e m₀) _) _

theorem reserve_limit {W : ℤ} (y₀ : Height.Limited κ α X W) (c : Deck F n)
    (σ : Fin n → ℤ) (L : List (Stroke F n)) : (reserve κ c σ X L:ℤ) ≤ W :=
  total y₀ _


end NR15.Avenue
