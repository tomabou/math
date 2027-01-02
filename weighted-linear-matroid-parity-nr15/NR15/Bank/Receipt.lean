import NR15.Bank.One

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bank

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
variable {S E : Set (Fin n)} {g g' : Fin n → Fin n}
  {ξ η : ℕ → Fin n → F} {m₀ : Mem ℕ}

variable {V W : ℕ → Fin n → F} {w₀ : Add r δ μ o ξ η}

variable {goal : Target F X n} {a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n}
  {P₁ : Page} {m₁ m₂ : Mem ℕ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}


def pinState (r : Middle.Layer F n) (b₀ : New F n) :=
  plug b₀.state (emit (b₀.change *ᵥ r.source))

def bill (r : Middle.Layer F n) (b₀ : New F n) (P₁ : Page)
    (v : Grid F) (l₀ : List (Cabinet F)) :=
  Dawn.total (Crown.job P₁.1 (pinState r b₀) v 0 P₁.2.1 P₁.2.2) l₀

structure Outcome (goal : Target F X n) (r : Middle.Layer F n) (a₁ a₀ : Old F n)
    (b₀ : New F n) (P₁ : Page) (K : Matrix (Fin n) (Fin n) F)
    (M N : (Fin n → F) →ₗ[F] (Fin n → F))
    (G : Matrix (Fin n) (Fin n) F) (z : Cabinet F) (v v' : Grid F)
    (l₀ : List (Cabinet F)) (L₁ : List (Stroke F n)) : Prop where
  value : K = transport b₀.change (transport r.change a₁.matrix)
  before : Corrected goal r.child r.price a₀.pile (transport r.change a₁.matrix)
    b₀.change (pinState r b₀,v)
  eligible : Eligible r goal.task P₁.2.2 (pinState r b₀) v 0 P₁.2.1 K M
    (b₀.change *ᵥ r.source)
  listed : Listed r.child (Recording.label goal.task) (pinState r b₀) K M
  old : Uncut.change K M = goal.raw
  settled : Settled r goal.task (pinState r b₀) z v' K G M N
  carries : Carries r.old (evalAt n z.1.1.1.2) (G*b₀.change*r.change)
  shown : Shown (Dawn.label r P₁.1 (pinState r b₀)) z (transport G K)
  proven : Proven P₁.1 (pinState r b₀) z G l₀ L₁ r
  count : l₀.length ≤ P₁.2.1
  motion : ∃ z', Dawn.Foot (Dawn.label r P₁.1 (pinState r b₀)) P₁.1
    (Dawn.lit P₁.1 (pinState r b₀) v 0 P₁.2.1 P₁.2.2) z' 1 G l₀ ∧
    z = unturn z' P₁.2.1 P₁.2.2
  visit : ∀ B, Supply r (pinState r b₀) K B → ∀ m,
    Dawn.Visit (Crown.job P₁.1 (pinState r b₀) B 0 P₁.2.1 P₁.2.2,m)
      (z,Dawn.recorded l₀ m) (bill r b₀ P₁ v l₀)

def Receipt (goal : Target F X n) (r : Middle.Layer F n) (a₁ a₀ : Old F n)
    (b₀ b₁ : New F n) (P₁ : Page) (G : Matrix (Fin n) (Fin n) F) (m₀ : Mem ℕ)
    (L₁ : List (Stroke F n)) (k : ℕ) :=
  ∃ K M N z v v' l₀, Outcome goal r a₁ a₀ b₀ P₁ K M N G z v v' l₀ L₁ ∧
    b₁ = newAt b₀ G r z ∧ m₀ = (Journal.pack n b₀.state z l₀).2 ∧ k = bill r b₀ P₁ v l₀


end NR15.Bank
