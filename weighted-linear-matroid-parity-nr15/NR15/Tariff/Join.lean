import NR15.Tariff.Spend
import NR15.Tariff.Path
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

theorem cost_join (p : Scale) (l : ℕ) (L₁ L₂ : List (Stroke F n)) (k₁ k₂ : ℕ) :
    cost p l (L₁++L₂) (k₁+k₂) = cost p l L₁ k₁ + cost p l L₂ k₂ := by
  unfold cost Volume.lighter
  rw [Volume.formed_append,Volume.fallen_append]
  omega

theorem join (a : charge p l u₀ u₁ b₀ b₁ L₁ k₁ t₁)
    (b : charge p l u₁ u₂ b₁ b₂ L₂ k₂ t₂) :
    charge p l u₀ u₂ b₀ b₂ (L₁++L₂) (k₁+k₂) (t₁+t₂) := by
  unfold charge at *
  rw [cost_join,Nat.mul_add]
  omega

structure Rules (x : Meter.Source F n) (g : Actual.Middle.Target F X n) : Prop where
  color : g.color = x.color
  wide : n ≤ x.scale.1.1
  dark : g.rows ≤ 2*x.scale.1.2
  mark : g.rows = x.scale.2.1
  low : 0 < n
  bar : 8 ≤ x.scale.2.2

theorem process (q : Chain.Process g₀ book d k o u₁ u₀ S E t b₀ b₁ m₀ L G u)
    (e : Rules x g₀) (a : x.State u₁) (y : x.scale.2.2 < mass x.scale E)
    (h : i ∈ E) (m : 4*l ≤ 3*mass x.scale E) (v : x.load u₁ i = x.load u₀ i + t) :
    charge x.scale l u₀ u₁ b₀ b₁ L u t := by
  induction q with
  | single r _ c _ w =>
    exact single a r (c.trans e.color)
      ⟨r.masked,y,m,e.low,e.wide,e.mark ▸ e.dark⟩ h w e.mark v
  | pair _ _ sub q₁ q₂ ih₁ ih₂ =>
    have d₀ := q₁.path.support.trans sub
    have v₁ := q₁.path
    have v₂ := q₂.path
    rw [e.color] at v₁ v₂
    have m' := Mouth.monotone (p:=x.scale) d₀
    have h' := d₀ h
    have u := y.trans_le m'
    obtain ⟨k,b₂⟩ := across v₂ a u h'
    have b₁ := (across v₁ k y h).2
    exact join (ih₁ k y h m (by omega)) (ih₂ a u h' (by omega) (by omega))


end NR15.Balance
