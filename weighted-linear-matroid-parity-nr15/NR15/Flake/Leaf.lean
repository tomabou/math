import NR15.Frost.Cast
import NR15.Chain.Pay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flake


open NR53 NR53.Front NR15.Handoff
open NR15.Chain (Answer test start unit size Send Join bottom fixed_unit fixed_test
  fixed_bottom blank pay_send pay_join Query Desk startAt Strip args after mask report dark axes
  fixed_report fixed_dark fixed_axes)
variable {F : Type} [Field F] [DecidableEq F] {δ c₀ c₁ c₂ T : ℝ}
  {x x' : Chain.Task F} {y y' y₁ y₂ : Answer F} {z z' w w' : Cabinet F}

def Leaf : Run.Row (Chain.Task F) (Answer F) := fun x y t =>
  Frost.RunOne (unit x) y.1 t ∧ y.2 = (x.1.1.2 (start x)).2.1

def Tree (δ : ℝ) := Bisect.Tree (test (F:=F)) bottom Leaf (Send δ) Join
def Result (δ : ℝ) : Run.Row (Chain.Task F) (Answer F) := fun x y t =>
  Tree δ (F:=F) ⟨x,y,size x,t⟩


theorem pay_leaf : Run.Bill F (Leaf (F:=F)) := by
  apply Run.Bill.uniform
  intro I a b t e
  have h₀ : Budget t := by
    intro i
    obtain ⟨_,_,_,_,_,_,_,u⟩ := (e i).1
    exact u
  have y := (fixed_unit.paid a h₀).seq (Frost.pay_one.paid (fun i => (e i).1))
  have q : Fixed F (fun a : Chain.Task F => (a.1.1.2 (start a)).2.1) := by unfold start; circuit
  exact (y.pair (q.paid a h₀)).congr fun i => Prod.ext rfl (e i).2.symm

theorem program (d₀ : 0 < δ) : Bisect.Program F (test (F:=F)) bottom Leaf (Send δ) Join :=
  ⟨blank,fixed_test,fixed_bottom,pay_leaf,pay_send d₀,pay_join⟩

theorem tree_time {w : Branch.Request (Chain.Task F) (Answer F)} (e : Tree δ w) : 1 ≤ w.time := by
  induction e with
  | leaf _ h => exact h
  | node _ k _ _ _ _ _ t _ _ p q =>
    exact le_trans k
      ((le_add_of_nonneg_right (add_nonneg (zero_le_one.trans p)
        (zero_le_one.trans q))).trans t)

theorem pay_result (d₀ : 0 < δ) : Run.Bill F (Result (F:=F) δ) := by
  apply Run.Bill.uniform
  intro I a b t e
  have u : ∀ i, Bisect.Output test bottom Leaf (Send δ) Join (a i,size (a i)+1)
      (b i) (t i) := fun i => ⟨_,Nat.lt_succ_self _,e i⟩
  have g := (program d₀).bill.paid u
  have f : Fixed F (fun x : Chain.Task F => (x,size x + 1)) := by unfold Chain.size; circuit
  have h₀ : Budget t := by
    intro i
    have w : Tree δ (⟨a i,b i,size (a i),t i⟩ : Branch.Request (Chain.Task F) (Answer F)) := e i
    exact tree_time w
  exact (f.paid a h₀).seq g




end NR15.Flake
