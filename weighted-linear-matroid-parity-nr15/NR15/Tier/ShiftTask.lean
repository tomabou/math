import NR15.Tier.ShiftCompact
import NR15.Recursive.Known

/-! One perturbed digit followed by doublings. The number of
additional digits is bounded by the rank alone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Shift
open NR53 NR53.Phase NR15.Digit Finset
variable {F : Type} [Field F] [DecidableEq F]

def scale (r : ℕ) := 8*(r+1)
def factor (r : ℕ) := 4*(r+1)

def shifted (x : Input F) (a : Carry F) : Carry F :=
  let t := a.2.2.2
  let m := x.rows + extra a
  let s := scale x.rows
  (a.1,noneChosen,a.2.2.1,t.1,tab 0 (m+extra a) (fun i => s*t.2.1 i + delta m i),
    t.2.2.1,tab 0 t.1 (fun j => s*t.2.2.2 j))

theorem read_shift (x : Input F) (a : Carry F) :
    Phase.prices x (shifted x a) = prices (scale x.rows) (Phase.prices x a) := by
  unfold Phase.prices readTree prices
  congr 1
  · funext i
    exact tab_in 0 (fun i => (scale x.rows:ℤ)*a.2.2.2.2.1 i + delta (x.rows+extra a) i) i.isLt
  · funext j
    exact tab_in 0 (fun j => scale x.rows*a.2.2.2.2.2.2 j) j.isLt

structure Task (F : Type) [Field F] where
  x : Input F
  a : Carry F
  pos : 0 < x.rows
  stamp : Stamp x.matrix x.weight (x.decode a.1) (physical x a) (Phase.prices x a)
  compact : NR53.Compact x.matrix x.weight (x.decode a.1) (physical x a) (Phase.prices x a)
  cuts : (Phase.prices x a).live.card = a.2.2.2.1

namespace Task
variable (t : Task F)
abbrev input := (t.x,t.a)
abbrev seed := t.x.decode t.a.1
abbrev initial := shifted t.x t.a
abbrev length := logFactor t.x.rows + 2
abbrev base : Input F :=
  (t.x.1,t.x.2.1,tab 0 t.x.pairs (fun i => (↑(2*(t.x.rows+1)):ℤ) * t.x.2.2 i - 1))
def adjusted (i : ℕ) := (factor t.x.rows : ℤ) * t.x.2.2 i + (if t.a.1 i then 1 else -1)

abbrev frame (j : ℕ) : Input F :=
  (t.x.1,t.x.2.1,if j = 0 then t.base.2.2 else tab 0 t.x.pairs (fun i => ((2:ℕ)^(j-1) : ℕ) * t.adjusted i))

theorem shape (j : ℕ) : (t.frame j).1 = t.x.1 := by cases j <;> rfl
theorem matrix (j : ℕ) :
    (t.frame j).2.1 = t.x.2.1 := by cases j <;> rfl

theorem pos_pairs : 0 < t.x.pairs := by
  have a := t.stamp.basis.2
  have b := Finset.card_le_univ (t.x.decode t.a.1)
  rw [Fintype.card_fin] at b
  have := t.pos
  omega

theorem scale_pos : 0 < scale t.x.rows := by unfold scale;omega

theorem zero_fee : currentCost t.base t.initial = fees (scale t.x.rows) t.x.weight := by
  have e : t.base.decode t.initial.2.1 = ∅ := by
    ext i
    simp [Input.decode,initial,shifted,noneChosen]
  funext i
  rw [currentCost,e]
  change Fin t.x.pairs at i
  change 4*t.base.weight i - 4*mark (fun i : Fin t.x.pairs => decide (i∈(∅ : Selection t.x.pairs))) i = _
  have h := tab_in 0 (fun i => (↑(2*(t.x.rows+1)):ℤ) * t.x.2.2 i - 1)
    (show i.val < t.x.pairs from i.isLt)
  simp [mark]
  dsimp only [base,Input.weight]
  rw [h]
  simp [fees,scale,Input.weight]
  ring

theorem start : Invariant t.base t.initial ∧ Recorded t.base t.initial := by
  have e := Shift.compact t.scale_pos t.compact
  rw [← read_shift] at e
  have b : NR53.Compact t.base.matrix (currentCost t.base t.initial)
      (t.base.decode t.initial.1) (physical t.base t.initial)
      (Phase.prices t.base t.initial) := by rw [zero_fee]; exact e
  refine ⟨b.stamp t.stamp.small,b,?_⟩
  change (Phase.prices t.x (shifted t.x t.a)).live.card = t.a.2.2.2.1
  rw [read_shift]
  exact (congrArg Finset.card (live t.scale_pos (Phase.prices t.x t.a))).trans t.cuts

end Task
end NR15.Tier.Shift
