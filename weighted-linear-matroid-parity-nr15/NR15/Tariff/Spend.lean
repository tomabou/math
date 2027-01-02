import NR15.Tariff.Cost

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

theorem tempo (j : Release r u₁ u₀ pg o) (e : i ∈ Bank.area r) :
    r.hours = fun y => r.hours i * flag (Bank.area r) y := by
  ext y
  unfold flag
  split
  next f => rw [mul_one,r.equal y i (j.one y f i e)]
  next f => rw [mul_zero];exact Nat.eq_zero_of_not_pos f

theorem paid (a : x.State u₁) (j : Release r u₁ u₀ pg o) (c : r.side = x.color)
    (m : x.scale.2.2 < mass x.scale (Bank.area r)) (s : i ∈ Bank.area r) :
    load x.scale (Meter.system u₁) = load x.scale (Meter.system u₀) +
      2*gives x.scale (Bank.area r) (r.hours i) := by
  have b := a.move j c m
  have t : Meter.value (factor x.scale) (Meter.system u₁) = fun y =>
      Meter.value (factor x.scale) (Meter.system u₀) y +
      (r.hours i * factor x.scale (Bank.area r)) * flag (Bank.area r) y := by
    ext y
    rw [Meter.Old.value_eq j a.type b.type]
    have w : r.hours y = r.hours i * flag (Bank.area r) y := congrFun (tempo j s) y
    rw [w,Nat.mul_right_comm]
  unfold load potential
  rw [t,total_plus,total_mul,total_flag]
  unfold gives
  ring

def charge (p : Scale) (l : ℕ) (u₀ u₁ : Bank.Old F n) (b₀ b₁ : Bank.New F n)
    (L : List (Stroke F n)) (k t : ℕ) :=
  support p (deck n b₀.state) + load p (deck n b₁.state) + load p (Meter.system u₀)
    + cost p l L k ≤
  support p (deck n b₁.state) + load p (deck n b₀.state) + load p (Meter.system u₁)
    + 5*(n+1)*t

theorem single (a : x.State u₁) (j : Release r u₁ u₀ pg o) (c : r.side = x.color)
    (s : Setup x.scale (Bank.area r) pg.1 l) (m : i ∈ Bank.area r)
    (u : Receipt g₀ r u₁ u₀ b₀ b₁ pg G m₀ L k) (r₁ : g₀.rows = x.scale.2.1)
    (d : x.load u₁ i = x.load u₀ i + pg.2.1) :
    charge x.scale l u₀ u₁ b₀ b₁ L k pg.2.1 := by
  have e := (Nat.add_left_cancel ((a.cost j c s.heavy i).symm.trans d))
  have v : 0 < r.hours i := m
  have f := receipt u s r₁ (v.trans_eq e)
  have y := paid a j c s.heavy m
  rw [e] at y
  unfold charge
  unfold pay at f
  omega


end NR15.Balance
