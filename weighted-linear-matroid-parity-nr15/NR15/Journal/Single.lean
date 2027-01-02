import NR15.Journal.Page

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Journal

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

open NR53.Front NR53.Phys NR15.Volume
variable {z z' z'' : Cabinet F} {m₀ m₁ m₂ : Mem ℕ}
 {ι : Type*} {T : ι → ℝ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}

open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
variable {r₀₀ : Middle.Layer F n} {f₀ : Mem Bool} {v₀ v₁ : Grid F}
  {U₀ : Type} {τ : Reprice.Task U₀ n} {Q₀ : Fin n → Fin n}
  {M₀ M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {K₀ : Matrix (Fin n) (Fin n) F}
  {l₀ : List (Cabinet F)}


variable {r₁ : ℕ} {e₀ : Middle.Segment}

def pack (n : ℕ) (z z' : Cabinet F) (l₀ : List (Cabinet F)) : Dawn.Landing F :=
  (z',Dawn.reduce z' (Dawn.recorded l₀ (levels n z)))

theorem once (v : (printed z).1.1 = n) (e : (printed z').1 = (printed z).1)
    (g₀ : ∀ m, Dawn.Visit (Crown.job f₀ z v₀ r₁ t e₀,m) (z',Dawn.recorded l₀ m)
      (Dawn.total (Crown.job f₀ z v₁ r₁ t e₀) l₀)) :
    head (Crown.job f₀ z v₀ r₁ t e₀) (pack n z z' l₀)
      (Dawn.total (Crown.job f₀ z v₁ r₁ t e₀) l₀) := by
  have x := Dawn.rate (Dawn.ready (Crown.job f₀ z v₁ r₁ t e₀)) f₀
  let u := Dawn.total (Crown.job f₀ z v₁ r₁ t e₀) l₀
  have s : (printed z).1.1 + 1 ≤ u :=
    x.trans ((Nat.le_add_right ..).trans (Nat.le_succ _))
  have b : ((printed z).1.1:ℝ) ≤ u := Nat.cast_le.mpr (by omega)
  have b' : ((printed z').1.1:ℝ) ≤ u := by rw [e];exact b
  unfold head
  dsimp only [Crown.job,pack]
  rw [v]
  exact ⟨_,g₀ _,rfl,v ▸ b,b',Nat.one_le_cast.mpr (by change 1 ≤ u;omega)⟩


end NR15.Journal
