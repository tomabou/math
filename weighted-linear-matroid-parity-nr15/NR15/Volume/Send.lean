import NR15.Volume.Budget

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
variable {K V J U : ℕ} {δ : ℝ}

variable {G : Matrix (Fin n) (Fin n) F} {z₀ z₁ : Glass F} {price : Mem ℤ}
  {A : Grid F} {Y : ℕ → Fin n → F}


open Matrix
def units (p : Scale) (h : ℕ) (κ : Archive F (Fin n)) (X : List (Fin n))
    (a b c : Deck F n) (σ : Fin n → ℤ) (L₁ L₂ : List (Stroke F n))
    (J N u l t : ℕ) :=
  N*(t+1) + usage u l p (future b L₁) + cost p h κ X a b c σ L₁ L₂ J

theorem application (d₀ : 0 ≤ δ) (y₀ : Span p a b χ ρ L₁ G z₀ z₁ price t)
    (w₀ : End κ b c L₂ χ ρ σ) (X : List (Fin n)) (s₀ : Space p χ u l t H N h J)
    (e : Lists A u l Y) :
    Lists (Compact.send (Rim.task p z₀ z₁ price A u l t H)) u l
      (fun j => G *ᵥ Y j) ∧
    ∃ D, Compact.Ready δ (Rim.task p z₀ z₁ price A u l t H) N D
      (rate δ N H * units p h κ X a b c σ L₁ L₂ J N u l t) := by
  obtain ⟨D,r₀,r₁⟩ := y₀.obtain_pass w₀ X s₀
  refine ⟨Compact.success r₀ e,D,(Compact.ready r₀ δ A).mono ?_⟩
  have q : Compact.count (Compact.index z₁ u) ≤ N :=
    (Compact.built _ _).bound.trans r₀.vertical
  exact (time d₀ s₀.height q (s₀.room.trans s₀.tall) (s₀.height.trans_le s₀.tall)
    s₀.right s₀.wide r₀.vertical _ _).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (cost_le y₀ s₀ r₁))
      (zero_le_one.trans (rate_pos d₀ s₀.height _)))


end NR15.Volume
