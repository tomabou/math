import NR15.Chain.Cost
import NR15.Chain.Base
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chain

open NR53 Front Wedge Phys Repair NR15.Bank NR15.Ridge NR15.Handoff
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b H N h J i k l m o t d R Q : ℕ}
 {a a₀ a₁ a₂ : Old F n} {b₀ b₁ b₂ : New F n} {z z' : Cabinet F}
 {p : Mouth.Scale} {S E U : Set (Fin n)} {χ : Fin n → Bool}
 {f : Mem Bool} {v w A V : Grid F} {m₀ m₁ m₂ : Mem ℕ}
 {G G₁ G₂ : Matrix (Fin n) (Fin n) F}
 {X : Type} {goal : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
 {ι : Type*} {T : ι → ℝ} {δ c₀ c₁ c₂ : ℝ} {book : Mem Page}
 {L L₁ L₂ L₃ : List (Stroke F n)}
 {κ : Spin.Archive F (Fin n)} {X₀ : List (Fin n)} {c : Deck F n} {σ : Fin n → ℤ}
variable {x : Task F} {y y₁ y₂ : Answer F} {s : Call F} {W : ℕ → Fin n → F}


theorem program (d₀ : 0 < δ) : Bisect.Program F (test (F:=F)) bottom Leaf (Send δ) Join :=
  ⟨blank,fixed_test,fixed_bottom,pay_leaf,pay_send d₀,pay_join⟩

theorem tree_time {w : Branch.Request (Task F) (Answer F)} (e : Tree δ w) : 1 ≤ w.time := by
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
  have f : Fixed F (fun x : Task F => (x,size x + 1)) := by unfold size; circuit
  have h₀ : Budget t := by
    intro i
    have w : Tree δ (⟨a i,b i,size (a i),t i⟩ : Branch.Request (Task F) (Answer F)) := e i
    exact tree_time w
  exact (f.paid a h₀).seq g


end NR15.Chain
