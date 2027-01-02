import NR15.Tariff.Join
import NR15.Ascent.Rise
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
variable {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}
  {fee : ℕ}

def usage (p : Scale) (L : List (Stroke F n)) (u fee : ℕ) :=
  2*Volume.fallen p L + 2*fee + u

def bound (x : Meter.Source F n) (u₀ u₁ : Bank.Old F n) (b₀ b₁ : Bank.New F n)
    (L : List (Stroke F n)) (k t fee : ℕ) :=
  support x.scale (deck n b₀.state) + load x.scale (deck n b₁.state) +
    load x.scale (Meter.system u₀) + 2*Descent.credit x u₀ + usage x.scale L k fee ≤
  support x.scale (deck n b₁.state) + load x.scale (deck n b₀.state) +
    load x.scale (Meter.system u₁) + 2*Descent.credit x u₁ + 5*(n+1)*t

theorem round (q : Ascent.Round x g₀ s u₁ u₀ i t b₀ b₁ L u)
    (e : Rules x g₀) :
    bound x u₀ u₁ b₀ b₁ L u t (Ascent.low x.scale (Slope.cell u₁ i) L) := by
  obtain ⟨_,_,_,_,_,v,_,a⟩ := q.data
  obtain ⟨j,l,_⟩ := v.touches
  have m := bottom v
  have y := small (e.bar.trans q.large.le) m.2
  have z := process a e v.live m.1 l y (v.depth l).1
  have r := q.plan.decay
  unfold charge cost at z
  unfold bound usage Ascent.low
  rw [show placed x.scale (Slope.cell u₁ i) =
    atCut x.scale ((mass x.scale (Slope.cell u₁ i)+1)/2) from rfl]
  omega

theorem fold (a : Ascent.Rise x g₀ strips d u₁ u₀ k t b₀ b₁ L u fee miss)
    (e : Rules x g₀) :
    bound x u₀ u₁ b₀ b₁ L u t fee := by
  induction a with
  | nil =>
    simp [bound,usage,Volume.fallen,Volume.events,Volume.weigh,Volume.number,losses]
  | cons _ q ih =>
    have v := round q e
    unfold bound usage at *
    rw [Volume.fallen_append,Nat.mul_add (5*(n+1))]
    omega


end NR15.Balance
