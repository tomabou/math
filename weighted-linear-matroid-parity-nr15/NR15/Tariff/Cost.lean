import NR15.Tariff.Series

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

def cost (p : Scale) (l : ℕ) (L : List (Stroke F n)) (k : ℕ) :=
  2*Volume.fallen p L + 2*Volume.lighter (atCut p l) L + k

def load (p : Scale) (a : Deck F n) := 8*potential p a
def support (p : Scale) (a : Deck F n) := 2*top p a
def pay (p : Scale) (S : Set (Fin n)) (t : ℕ) :=
  2*gives p S t + 5*(n+1)*t

theorem step (a : Outcome g₀ r u₁ u₀ b₀ pg J M O G z v v' zs L)
    (s : Setup p (area r) pg.1 l) (j : g₀.rows = p.2.1) (t : 0 < pg.2.1) :
    support p (deck n b₀.state) + load p (deck n z) + cost p l L (Bank.bill r b₀ pg v zs)
      ≤ support p (deck n z) + load p (deck n b₀.state) + pay p (area r) pg.2.1 := by
  obtain ⟨z₀,m,_⟩ := a.motion
  let y := Dawn.lit pg.1 (pinState r b₀) v 0 pg.2.1 pg.2.2
  have e : has p n y := ⟨a.before.width.trans (by rw [j]),rfl⟩
  have h : leftTime y = pg.2.1 := rfl
  obtain ⟨q₁,q₂,q₃⟩ := clock (p:=p) m
  rw [h] at q₁ q₃
  have b := series s a.proven.follows a.proven.axis.trail (fun z s => q₂ z s e)
  rw [q₁] at b
  have k : Bank.bill r b₀ pg v zs ≤ 2*Dawn.toll pg.1 zs + 1 := by
    change Tide.price y pg.1 + Dawn.toll pg.1 zs + 1 ≤ _
    have y₀ : Tide.price y pg.1 ≤ Dawn.toll pg.1 zs := q₃ t
    omega
  have z₁ : deck n (pinState r b₀) = deck n b₀.state := rfl
  rw [z₁] at b
  have x : 2*((n+1)*2*pg.2.1) + 1 ≤ 5*(n+1)*pg.2.1 := by
    rw [show 2*((n+1)*2*pg.2.1) = 4*((n+1)*pg.2.1) by ring,Nat.mul_assoc 5]
    have : 0 < (n+1)*pg.2.1 := Nat.mul_pos (Nat.succ_pos n) t
    omega
  unfold cost support load pay
  omega

theorem receipt (a : Receipt g₀ r u₁ u₀ b₀ b₁ pg G m₀ L k)
    (s : Setup p (area r) pg.1 l) (j : g₀.rows = p.2.1) (t : 0 < pg.2.1) :
    support p (deck n b₀.state) + load p (deck n b₁.state) + cost p l L k
      ≤ support p (deck n b₁.state) + load p (deck n b₀.state) + pay p (area r) pg.2.1 := by
  obtain ⟨_,_,_,_,_,_,_,a,rfl,_,rfl⟩ := a
  exact step a s j t


end NR15.Balance
