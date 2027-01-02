import NR15.Tariff.Weights

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Balance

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

theorem across (r₀ : Chain.Path x.color book d k o u₁ u₀ S E t)
    (a : x.State u₁) (y : x.scale.2.2 < mass x.scale E) (h : i ∈ E) :
    x.State u₀ ∧ x.load u₁ i ≤ x.load u₀ i + t := by
  induction r₀ with
  | single w =>
    obtain ⟨r,q,c,rfl⟩ := w.actual
    exact ⟨a.move q c y,by rw [a.cost q c y,w.time];exact Nat.add_le_add_left (q.hour i) _⟩
  | cons w v sub ih =>
    obtain ⟨r,q,c,rfl⟩ := w.actual
    have l := y.trans_le (Mouth.monotone (v.support.trans sub))
    obtain ⟨p,f⟩ := ih (a.move q c l) y h
    refine ⟨p,?_⟩
    rw [a.cost q c l,w.time,← Nat.add_assoc]
    exact Nat.add_le_add f (q.hour i)

theorem bottom (v : Pursuit.Train x S book d u₁ u₀ i E k t) :
    x.scale.2.2 < mass x.scale E ∧ 3*mass x.scale S < 4*mass x.scale E := by
  induction v with
  | one _ l _ _ => exact ⟨l.high,l.next⟩
  | more _ _ _ _ ih => exact ih


end NR15.Balance
