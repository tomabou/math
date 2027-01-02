import NR15.Tariff.Fold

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

def share (m : Fin n) (a : Deck F n) (i : Fin n) :=
  Meter.value (fun U => flag U m) a i

def gap (m : Fin n) (e : Stroke F n) (j : Fin n) :=
  if m ∈ part e.right.pin j then 0 else e.rise j

def loss (m : Fin n) (L : List (Stroke F n)) (j : Fin n) :=
  (L.map (fun e => gap m e j)).sum

theorem gap_le (w : Look A z P) (a : Dune.Placed q f z A P)
    (v : (stroke w).Valid) (h : Marked C f) (m j : Fin n) :
    share m (stroke w).right j + gap m (stroke w) j ≤
      share m (stroke w).left j + elapsed z * flag C j := by
  by_cases b : j ∈ C
  · rw [show flag C j = 1 from ite_eq_left b,mul_one]
    by_cases g : w.guide.stage.level j = 2
    · have y := hot w v g (fun U => flag U m)
      change share m (stroke w).right j ≤ share m (stroke w).left j +
        elapsed z * flag (part (stroke w).right.pin j) m at y
      have e := w.pos
      have k := v.up.one j
      unfold gap
      unfold Balance.flag at y
      split_ifs at * <;> simp only [Nat.mul_zero,Nat.mul_one] at * <;> omega
    have c := cold w v g (fun U => flag U m)
    have l : (stroke w).rise j = 0 := ite_eq_right (show ¬Recording.newFrame w.guide j from fun t => g t.1)
    rw [gap,l,ite_self,add_zero]
    exact c.trans (Nat.le_add_right ..)
  have d : (stroke w).right.pole j = (stroke w).left.pole j :=
    a.pile_off (Bool.eq_false_iff.mpr (mt (h j).mp b))
  rw [gap,(still v d).1,ite_self,add_zero,share,share,(idle v d).2]
  exact Nat.le_add_right ..

end NR15.Reach
