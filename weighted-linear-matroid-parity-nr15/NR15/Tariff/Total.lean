import NR15.Tariff.Axis
import NR15.Tariff.Clock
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

def atCut (p : Scale) (l : ℕ) : Scale := (p.1,p.2.1,l)
def gives (p : Scale) (C : Set (Fin n)) (t : ℕ) := (4*(t*factor p C))*mass p C

theorem add_gives (p : Scale) (C : Set (Fin n)) (t u : ℕ) :
    gives p C (t+u) = gives p C t + gives p C u := by
  simp only [gives,Nat.add_mul,Nat.mul_add]

theorem spent (v : e.Valid) (p : Scale) (C : Set (Fin n)) (l : ℕ) :
    total p (due p C l e) = top p e.left + loss p C e.left.pin + loss p C e.right.pin +
      2*Volume.fallen p [e] + Volume.lighter (atCut p l) [e] + 4*potential p e.right := by
  rw [atCut,lighter v,Volume.fallen_one v]
  unfold due
  simp only [total_plus,total_mul,total_flag]
  rfl

theorem got (p : Scale) (C : Set (Fin n)) (t : ℕ) (e : Stroke F n) :
    total p (get p C t e) = top p e.right + 4*potential p e.left + gives p C t := by
  unfold get profit
  simp only [total_plus,total_mul,total_flag]
  rfl

theorem tick (s : Setup p C f l) (w : Look A z P) (a : Dune.Placed q f z A P)
    (v : (stroke w).Valid) (h : has p n z) :
    top p (stroke w).left + 4*potential p (stroke w).right +
      Volume.fallen p [stroke w] + Volume.lighter (atCut p l) [stroke w] + Dawn.fee z f ≤
    top p (stroke w).right + 4*potential p (stroke w).left +
      gives p C (elapsed z) + (n+1)*2*elapsed z := by
  have r := total_le p (axis s w a v)
  rw [spent v,got] at r
  rw [Volume.fallen_one v] at r ⊢
  have := shapes w a s h
  have := Nat.le_mul_of_pos_right ((n+1)*2) w.pos
  omega


end NR15.Balance
