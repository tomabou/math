import NR15.Wake.Total
import NR15.Deposit.Bill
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
variable [NeZero n] [Fintype X] {z₀ : ℝ} {E₀ : Chain.Desk F}

theorem deliver (r : Ascent.Rise x g₀ strips 0 u₁ u₀ k t b₀ b₁ L u fee miss)
    (y : 0 ≤ τ) (a : Ascent.Shape x g₀ N h J₀) (w : 8 ≤ x.scale.2.2)
    (d : Peak.Common x g₀ C₀) (m : Peak.Fit x g₀ C₀ u₀ b₀)
    (c : load x.scale (deck n b₀.state) ≤ load x.scale (Meter.system u₀))
    (b : Surcharge x b₁ Q) (l : Chain.Filled g₀.rows x.cap u₀ b₀ D₀)
    (p₀ : 0 ≤ z₀) (p₁ : multiplier τ N x.cap J₀ ≤ z₀) (v : Flake.Same D₀ E₀) :
    load x.scale (deck n b₁.state) + (Volume.fallen x.scale L + fee) ≤
        load x.scale (Meter.system u₁) + extra x ∧
    (∀ Y, Reach.Cover x Y → miss Y ≤ 32*(x.hit.toFinset.card * depth x)) ∧
    ∃ D₁ E₁ key T, Chain.Filled g₀.rows x.cap u₁ b₁ D₁ ∧ Flake.Same D₁ E₁ ∧
      Journal.Stores (deck n b₁.state) L key ∧ Flake.rebuild τ ((strips,k),E₀) E₁ T ∧
      Flake.noted_run τ (((strips,k),E₀),n,Journal.levels n b₀.state) (E₁,key) (T+k*n) ∧
      T + z₀ * (load x.scale (deck n b₁.state) : ℝ) ≤
        z₀ * (load x.scale (Meter.system u₁) : ℝ) + z₀ * cost x N h Q + 1 := by
  have es := rules a d.color w
  refine ⟨?_,?_,?_⟩
  · have p := receive r es c
    unfold usage at p
    omega
  · intro Y cover
    have p := (Peak.spend d r cover m).2
    exact ((Nat.le_add_left ..).trans p).trans (Nat.mul_le_mul_left _ (Reach.initial x u₁))
  obtain ⟨Z,α,e,f⟩ := b
  obtain ⟨q,g⟩ := Peak.spend d r e m
  obtain ⟨_,_,_,s,j,kf,kr,ku⟩ := r.ordered y a (final r.top) f l v
  have va := actual r es c ((Nat.le_add_left ..).trans g) N h Q
  exact ⟨_,_,_,_,s,j,kf,kr,ku,combine p₀ p₁
    (scaled y a.frame.height x.scale L J₀ N h t fee u (miss Z) Q) va⟩


end NR15.Deposit
