import NR15.Span.List

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reach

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
variable {Z : List (Fin n)}

theorem minor.single (a : x.State u₁) (j : Release r u₁ u₀ pg o) (c : r.side = x.color)
    (h : x.scale.2.2 < mass x.scale (Bank.area r)) (p₀ : m ∈ Bank.area r)
    (u : Receipt g₀ r u₁ u₀ b₀ b₁ pg G m₀ L k)
    (d : x.load u₁ m = x.load u₀ m + pg.2.1) :
    minor u₀ u₁ b₀ b₁ m L := by
  obtain ⟨_,_,_,_,_,_,_,w,rfl,_,_⟩ := u
  obtain ⟨_,v,_⟩ := w.motion
  have y : r.hours m = pg.2.1 := Nat.add_left_cancel ((a.cost j c h m).symm.trans d)
  intro i
  have l := gap_list j.masked w.proven.follows w.proven.axis.trail m i
  rw [(clock (p:=x.scale) v).1] at l
  have z := Meter.Old.value_eq j a.type (a.move j c h).type (fun U => flag U m) i
  rw [show flag (Bank.area r) m = 1 from ite_eq_left p₀,mul_one,congrFun (tempo j p₀) i,y] at z
  change share m _ i + loss m L i ≤ share m (deck n b₀.state) i + pg.2.1 * flag (Bank.area r) i at l
  change share m (Meter.system u₁) i = share m (Meter.system u₀) i + pg.2.1 * flag (Bank.area r) i at z
  rw [z,add_comm (share m (Meter.system u₀) i),
    ← Nat.add_assoc]
  exact Nat.add_le_add_right l _


end NR15.Reach
