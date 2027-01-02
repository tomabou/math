import NR15.Tariff.Frame
import NR15.Tariff.Idle
import NR15.Tariff.Rise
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

def profit (p : Scale) (C : Set (Fin n)) (t : ℕ) (i : Fin n) :=
  (4*(t*factor p C))*flag C i

def due (p : Scale) (C : Set (Fin n)) (l : ℕ) (e : Stroke F n) (i : Fin n) :=
  dyadic (size p e.left.pin i) + flag (thin p C e.left.pin) i +
    flag (thin p C e.right.pin) i + 2*e.fall i + fresh p l e i +
    4*Meter.value (factor p) e.right i
def get (p : Scale) (C : Set (Fin n)) (t : ℕ) (e : Stroke F n) (i : Fin n) :=
  dyadic (size p e.right.pin i) + 4*Meter.value (factor p) e.left i + profit p C t i

theorem axis (s : Setup p C f l) (w : Look A z P) (a : Dune.Placed q f z A P)
    (v : (stroke w).Valid) (i : Fin n) :
    due p C l (stroke w) i ≤ get p C (elapsed z) (stroke w) i := by
  by_cases b : i ∈ C
  · have x := cap p (inside s.marks a) b
    have y := cap p (inside s.marks (a.next w)) b
    unfold due get
    rw [thin_fee _ _ _ b,thin_fee _ _ _ b,profit,show flag C i = 1 from ite_eq_left b,Nat.mul_one,
      factor_unit p C]
    have e := w.pos
    by_cases g : w.guide.stage.level i = 2
    · have r := hot w v g (factor p)
      rw [factor_unit] at r
      have d : (stroke w).fall i = 0 := ite_eq_right (hot_off w g)
      have j := saving (M:=mass p (Set.univ : Set (Fin n))) (a:=size p (stroke w).left.pin i) (b:=size p (stroke w).right.pin i) s.heavy e (hot_size w v g p) y s.small (v.up.one i)
      rw [d,Nat.mul_zero,add_zero,fresh]
      change Meter.value (factor p) (stroke w).right i ≤ Meter.value (factor p) (stroke w).left i +
        elapsed z * unit (mass p (Set.univ : Set (Fin n))) p.2.2 (size p (stroke w).right.pin i) at r
      change dyadic (size p (stroke w).left.pin i) +
        light (mass p C) (size p (stroke w).left.pin i) +
        light (mass p C) (size p (stroke w).right.pin i) +
        (if size p (stroke w).right.pin i ≤ l then (stroke w).rise i else 0) + _ ≤ _ at j
      omega
    have h : (stroke w).rise i = 0 := ite_eq_right
      (show ¬Recording.newFrame w.guide i from fun r => g r.1)
    rw [fresh,h,ite_self,add_zero]
    have y₀ := cold w v g (factor p)
    change Meter.value (factor p) (stroke w).right i ≤ Meter.value (factor p) (stroke w).left i at y₀
    change size p (stroke w).left.pin i ≤ mass p C at x
    have u₁ := stop (b:=size p (stroke w).right.pin i) s.heavy e x (v.down.one i) (Mouth.monotone (Set.subset_univ C))
    omega
  have d : (stroke w).right.pole i = (stroke w).left.pole i :=
    a.pile_off (Bool.eq_false_iff.mpr (mt (s.marks i).mp b))
  exact (passive v d p l b).le.trans (Nat.le_add_right _ _)


end NR15.Balance
