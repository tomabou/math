import NR15.Deposit.Final

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Deposit

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}
variable {zs : List (Cabinet F)} {v : Grid F} {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) F}
open NR15.Bank
variable {X : Type} {g₀ : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
  {pg : Bank.Page} {o : ℕ} {b₀ b₁ b₂ : Bank.New F n} {m₀ : Mem ℕ}
  {u₀ u₁ u₂ : Bank.Old F n} {v' : Grid F} {J : Matrix (Fin n) (Fin n) F}
  {M O : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {x : Meter.Source F n} {book : Mem Bank.Page} {k₁ k₂ t₁ t₂ d₁ d₂ j₀ j₁ j₂ j₃ : ℕ}
  {g₁ : Mem ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}
variable {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}
  {fee : ℕ}
open NR15.Balance
variable {C₀ : Matrix (Fin n) (Fin n) F} {Z : List (Fin n)}
  {Q J₀ e₀ : ℕ} {τ : ℝ} {α : Spin.Structure (Fin n)} {κ : Spin.Archive F (Fin n)}
  {D₀ D₁ : Chain.Desk F}

variable [NeZero n] [Fintype X] {z₀ : ℝ}

def Surcharge (x : Meter.Source F n) (b : Bank.New F n) (Q : ℕ) :=
  ∃ Z α, Reach.Cover x Z ∧ Height.Limited (Tower.stored n b.state) α Z (Q:ℤ)

/-- A complete replay of the large heads from stored segments, including the full
table and auxiliary row costs. Only labels chosen after the replay are used in its proof. -/
theorem replay (r : Ascent.Rise x g₀ strips 0 u₁ u₀ k t b₀ b₁ L u fee miss)
    (y : 0 ≤ τ) (a : Ascent.Shape x g₀ N h J₀) (w : 8 ≤ x.scale.2.2)
    (d : Peak.Common x g₀ C₀) (m : Peak.Fit x g₀ C₀ u₀ b₀)
    (c : load x.scale (deck n b₀.state) ≤ load x.scale (Meter.system u₀))
    (b : Surcharge x b₁ Q) (l : Chain.Filled g₀.rows x.cap u₀ b₀ D₀)
    (p₀ : 0 ≤ z₀) (p₁ : multiplier τ N x.cap J₀ ≤ z₀) :
    Peak.Fit x g₀ C₀ u₁ b₁ ∧
      ∃ D₁ T, Chain.Filled g₀.rows x.cap u₁ b₁ D₁ ∧
        Ascent.rebuild τ ((strips,k),D₀) D₁ T ∧
        T + z₀ * (load x.scale (deck n b₁.state) : ℝ) ≤
          z₀ * (load x.scale (Meter.system u₁) : ℝ) + z₀ * cost x N h Q + 1 := by
  obtain ⟨Z,α,e,f⟩ := b
  obtain ⟨q,g⟩ := Peak.spend d r e m
  obtain ⟨D₁,s,j⟩ := r.total y a (final r.top) f l
  have v := actual r (rules a d.color w) c ((Nat.le_add_left ..).trans g) N h Q
  exact ⟨q,D₁,_,s,j,combine p₀ p₁ (scaled y a.frame.height x.scale L J₀ N h t fee u (miss Z) Q) v⟩


end NR15.Deposit
