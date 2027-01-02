import NR15.Volume.Span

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


def cost (p : Scale) (h : ℕ) (κ : Archive F (Fin n)) (X : List (Fin n))
    (a b c : Deck F n) (σ : Fin n → ℤ) (L₁ L₂ : List (Stroke F n)) (J : ℕ) :=
  fallen p L₁ + lighter p L₁ + J * allowance p h κ X a b c σ L₁ L₂

theorem cost_add (p : Scale) (h J : ℕ) (q : Trail a b L₁)
    (e : Trail b c L₂) (v₀ : Trail c y L₃) :
    cost p h κ X a b y σ L₁ (L₂++L₃) J + cost p h κ X b c y σ L₂ L₃ J =
      cost p h κ X a c y σ (L₁++L₂) L₃ J := by
  unfold cost lighter
  rw [← allowance_add p h q e v₀,fallen_append,formed_append,mul_add]
  omega

def usage (u l : ℕ) (p : Scale) (g : Fin n → ℕ) :=
  min (u*l) (l + mass p (live g))

theorem usage_le (v₀ : u ≤ n) (e : Fits p u l) (r₁ : Reads a g z₁) :
    Compact.count (Compact.index z₁ u) * l ≤ usage u l p g :=
  le_min (Nat.mul_le_mul_right _ (Compact.built _ _).bound) (count_le e r₁ v₀)

theorem cost_le (w₀ : Span p a b χ ρ L₁ G z₀ z₁ price t)
    (s₀ : Space p χ u l t H N h J) (e : h*D ≤ allowance p h κ X a b c σ L₁ L₂) :
    work N t (Compact.count (Compact.index z₁ u)) l (Rim.marks p u a b L₁) H D ≤
      N*(t+1) + usage u l p (future b L₁) + cost p h κ X a b c σ L₁ L₂ J := by
  have x : N*H*D ≤ J * allowance p h κ X a b c σ L₁ L₂ := by
    refine (Nat.mul_le_mul_right D s₀.slab).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ e
  have := usage_le s₀.color.1 s₀.fit w₀.upper
  have := marks_le s₀.fit w₀.actual.trail
  unfold work cost
  omega


end NR15.Volume
