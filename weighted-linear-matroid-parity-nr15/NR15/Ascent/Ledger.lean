import NR15.Ascent.Rise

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

def gap (p : Mouth.Scale) (h : ℕ) (κ : Spin.Archive F (Fin n)) (Z : List (Fin n))
    (b₀ b₁ : New F n) (c : Deck F n) (σ : Fin n → ℤ)
    (L₁ L₂ : List (Stroke F n)) :=
  Volume.credit p h κ Z (deck n b₀.state) c σ (L₁++L₂) -
    Volume.credit p h κ Z (deck n b₁.state) c σ L₂

theorem gap_add (p : Mouth.Scale) (h : ℕ)
    (l : Trail (deck n b₀.state) (deck n b₁.state) L₁)
    (r : Trail (deck n b₁.state) (deck n b₂.state) L₂)
    (t : Trail (deck n b₂.state) c L₃) :
    gap p h κ Z b₀ b₁ c σ L₁ (L₂++L₃) + gap p h κ Z b₁ b₂ c σ L₂ L₃ =
      gap p h κ Z b₀ b₂ c σ (L₁++L₂) L₃ := by
  have w := Volume.monotone_credit (κ:=κ) (X:=Z) (σ:=σ) p h l (r.chain t)
  have v := Volume.monotone_credit (κ:=κ) (X:=Z) (σ:=σ) p h r t
  unfold gap
  rw [List.append_assoc]
  omega

def ledger (p : Mouth.Scale) (N h J : ℕ) (κ : Spin.Archive F (Fin n)) (Z : List (Fin n))
    (b₀ b₁ : New F n) (c : Deck F n) (σ : Fin n → ℤ)
    (L₁ L₂ : List (Stroke F n)) (k t w z : ℕ) :=
  2*(N*(t+k)) + Volume.fallen p L₁ + w + J * (gap p h κ Z b₀ b₁ c σ L₁ L₂ + h*z)

theorem ledger_add (p : Mouth.Scale) (h : ℕ)
    (l : Trail (deck n b₀.state) (deck n b₁.state) L₁)
    (r : Trail (deck n b₁.state) (deck n b₂.state) L₂)
    (e : Trail (deck n b₂.state) c L₃) :
    ledger p N h J κ Z b₀ b₁ c σ L₁ (L₂++L₃) k t w z₀ +
      ledger p N h J κ Z b₁ b₂ c σ L₂ L₃ 1 b w₀ z₁ =
      ledger p N h J κ Z b₀ b₂ c σ (L₁++L₂) L₃ (k+1) (b+t) (w+w₀) (z₀+z₁) := by
  unfold ledger
  rw [← gap_add p h l r e,Volume.fallen_append]
  ring

theorem ledger_one (p : Mouth.Scale) (S : Set (Fin n)) :
    Chain.sum N t (placed p S) S
      (Volume.cost (placed p S) h κ Z (deck n b₀.state) (deck n b₁.state) c σ L₁ L₂ J) =
    ledger p N h J κ Z b₀ b₁ c σ L₁ L₂ 1 t (low p S L₁) (missing p S Z L₁) := by
  have r : Mouth.mass (placed p S) S = Mouth.mass p S := rfl
  have l : Volume.fallen (placed p S) L₁ = Volume.fallen p L₁ := rfl
  have e : Volume.allowance (placed p S) h κ Z (deck n b₀.state) (deck n b₁.state)
      c σ L₁ L₂ = gap p h κ Z b₀ b₁ c σ L₁ L₂ + h*missing p S Z L₁ := rfl
  rw [Chain.sum,Volume.cost,ledger,low,l,e,r]
  omega


end NR15.Ascent
