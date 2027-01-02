import NR15.Volume.Credit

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


def allowance (p : Scale) (h : ℕ) (κ : Archive F (Fin n)) (X : List (Fin n))
    (a b c : Deck F n) (σ : Fin n → ℤ) (L₁ L₂ : List (Stroke F n)) :=
  credit p h κ X a c σ (L₁++L₂) - credit p h κ X b c σ L₂ + h * hits p X L₁

theorem choose_depth (q : Trail a b L₁) (y : Course χ b c L₂ ρ σ)
    (s₀ : Scope p b χ (future b L₁) t) (v₀ : Firm c χ) (z : Sums c)
    (w₀ : Whole κ c σ) (X : List (Fin n)) (n₀ : 0 < n) (h₀ : h ≤ p.2.2) :
    ∃ D, (∀ i, Chief p b (future b L₁) i →
      Mouth.Bound b ρ i (cut p b (future b L₁) i) D) ∧
      h*D ≤ allowance p h κ X a b c σ L₁ L₂ := by
  obtain ⟨i,f,_,v,g⟩ := needs y s₀.table z w₀ s₀.frame X p n₀
  refine ⟨_,g,?_⟩
  have := extras_pay q s₀ v v₀ X h₀
  unfold allowance
  omega

theorem allowance_add (p : Scale) (h : ℕ) (q : Trail a b L₁)
    (e : Trail b c L₂) (v₀ : Trail c y L₃) :
    allowance p h κ X a b y σ L₁ (L₂++L₃) + allowance p h κ X b c y σ L₂ L₃ =
      allowance p h κ X a c y σ (L₁++L₂) L₃ := by
  have l := monotone_credit (κ:=κ) (X:=X) (σ:=σ) p h q (e.chain v₀)
  have m := monotone_credit (κ:=κ) (X:=X) (σ:=σ) p h e v₀
  unfold allowance
  rw [List.append_assoc,hits_add,Nat.mul_add h]
  omega

theorem allowance_cap (p : Scale) (h : ℕ) (q : Height.Limited κ α X (k:ℤ))
    (a c : Deck F n) (σ : Fin n → ℤ) (L : List (Stroke F n)) :
    allowance p h κ X a c c σ L [] ≤ fallen p L + h*k + h * hits p X L := by
  rw [allowance,List.append_nil]
  exact Nat.add_le_add_right ((Nat.sub_le ..).trans (credit_bound p h q a c σ L)) _


end NR15.Volume
