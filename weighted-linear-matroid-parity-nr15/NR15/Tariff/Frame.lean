import NR15.Tariff.Loss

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

structure Setup (p : Scale) (C : Set (Fin n)) (f : Mem Bool) (l : ℕ) : Prop where
  marks : Marked C f
  heavy : p.2.2 < mass p C
  small : 4*l ≤ 3 * mass p C
  rank : 0 < n
  wide : n ≤ p.1.1
  rows : p.2.1 ≤ 2*p.1.2

def has (p : Scale) (n : ℕ) (z : Cabinet F) :=
  (Repair.printed z).1 = (n,p.2.1) ∧ z.1.2.1 = 0

theorem inside (m : Marked C f) (v : Dune.Placed q f z A P) : Inside C (deck n z).pin := by
  have u : (deck n z).pin = Wedge.home A := (Phys.printed v.stacked.root.data).1
  intro i j h
  rw [u] at h
  rw [← m i,← m j,v.scope i j ((v.pin (i:=i)).symm.trans
    ((congrArg q h).trans (v.pin (i:=j))))]

theorem tariff (b : Setup p C f l) (v : Dune.Placed q f z A P) (h : has p n z) :
    Tide.price z f ≤ n+1+loss p C (deck n z).pin := by
  have u : (deck n z).pin = Wedge.home A := (Phys.printed v.stacked.root.data).1
  rw [Tide.price,h.2,Nat.mul_zero,Nat.add_zero]
  exact scan (Scan.sound v.stacked.root.data) h.1
    (fun i => by rw [u]; exact v.stacked.root.data.hub i)
    b.marks (inside b.marks v) b.rank b.rows b.wide

theorem incoming {zs : List (Cabinet F)} (b : Setup p C f l) (s : Crown.Relates q f (z::zs) (e::L))
    (h : has p n z) :
    Tide.price z f ≤ n+1+loss p C e.left.pin := by
  cases s with
  | cons _ v _ => exact tariff b v h


end NR15.Balance
