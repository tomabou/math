import NR15.Tariff.Gain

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

theorem still (v : e.Valid) (d : e.right.pole i = e.left.pole i) :
    e.rise i = 0 ∧ e.fall i = 0 ∧
      (∀ k, k ≤ high e.left i → zone e.left k i = zone e.right k i) := by
  have l : high e.right i = high e.left i := congrArg (fun h : Pile F => h.2.1) d
  have s := v.height i
  have h := v.exclusive i
  have g : e.rise i = 0 ∧ e.fall i = 0 := by omega
  exact ⟨g.1,g.2,fun _ t => (v.zone_eq t (by rw [g.1,g.2])).2.1⟩

theorem idle (v : e.Valid) (d : e.right.pole i = e.left.pole i) :
    part e.left.pin i = part e.right.pin i ∧
      Meter.value φ e.right i = Meter.value φ e.left i := by
  have u := (still v d).2.2
  refine ⟨?_,?_⟩
  · simpa only [Meter.zero,part] using u 0 (Nat.zero_le _)
  unfold Meter.value
  have l : high e.right i = high e.left i := congrArg (fun h : Pile F => h.2.1) d
  rw [l]
  exact sum_congr rfl fun j h => by
    rw [Meter.bill,Meter.bill,d,u j (mem_range.mp h).le]

def fresh (p : Scale) (l : ℕ) (e : Stroke F n) (i : Fin n) : ℕ :=
  if size p e.right.pin i ≤ l then e.rise i else 0

theorem lighter (v : e.Valid) (p : Scale) (l : ℕ) :
    Volume.lighter ((p.1),(p.2.1),l) [e] = total p (fresh p l e) := by
  rw [Volume.lighter,Volume.formed_one v]
  unfold Volume.weigh total
  refine sum_congr rfl fun i _ => ?_
  simp only [Ridge.point,Meter.zero,fresh,size,part]
  have r : Mouth.mass (p.1,p.2.1,l) (Slope.bundle e.right.pin i) = Mouth.mass p (Slope.bundle e.right.pin i) := rfl
  rw [r]
  congr 1

theorem passive (v : e.Valid) (d : e.right.pole i = e.left.pole i)
    (p : Scale) (l : ℕ) (r : i ∉ C) :
    dyadic (size p e.left.pin i) + flag (thin p C e.left.pin) i +
      flag (thin p C e.right.pin) i + 2*e.fall i + fresh p l e i +
      4*Meter.value (factor p) e.right i =
    dyadic (size p e.right.pin i) + 4*Meter.value (factor p) e.left i := by
  have u := still v d
  have m := idle (φ:=factor p) v d
  simp [flag,thin,r,u.1,u.2.1,fresh,size,m.1,m.2]


end NR15.Balance
