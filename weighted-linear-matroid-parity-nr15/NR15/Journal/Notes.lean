import NR15.Journal.Frame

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


def Stores (b : Deck F n) (L : List (Stroke F n)) (m₀ : Mem ℕ) :=
  ∀ i : Fin n, m₀ i.val = low b i L

theorem Stored_start (n : ℕ) (z : Cabinet F) :
    Stores (deck n z) [] (levels n z) := fun i => tab_in _ _ i.isLt

theorem Stores.merge (q : Trail a b L₁) (v : Trail b c L₂)
    (x₁ : Stores b L₁ m₀) (x₂ : Stores c L₂ m₁) : Stores c (L₁++L₂) (meet n m₀ m₁) := by
  intro i
  rw [meet,tab_in _ _ i.isLt,q.low_append v,x₁ i,x₂ i]

theorem Stores.first (e : Stores b L m₀) :
    Reads (deck n z) (Ridge.width (deck n z) b L) (showGlass n z m₀) := by
  have g := proof_glass n z (depth n z m₀)
  have w : (fun i : Fin n => depth n z m₀ i.val) = Ridge.width (deck n z) b L := by
    ext i
    rw [depth,tab_in _ _ i.isLt,e i]
    rfl
  rwa [w] at g

theorem Stores.last (e : Stores (deck n z) L m₀) :
    Reads (deck n z) (future (deck n z) L) (showGlass n z m₀) := by
  have g := proof_glass n z (depth n z m₀)
  have w : (fun i : Fin n => depth n z m₀ i.val) = future (deck n z) L := by
    ext i
    rw [depth,tab_in _ _ i.isLt,e i]
    rfl
  rwa [w] at g

theorem launch {l₀ : List (Cabinet F)} (q : Trail (deck n z) (deck n z') L)
    (e : Ridge.Recorded n z' l₀ L) :
    Stores (deck n z') L (Dawn.reduce z' (Dawn.recorded l₀ (levels n z))) := by
  intro i
  rw [e _ i,levels,tab_in _ _ i.isLt]
  exact min_eq_right (q.start i)


end NR15.Journal
