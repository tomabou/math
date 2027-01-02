import NR15.Chain.Input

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


theorem fixed_test : Fixed F (test (F:=F)) := by unfold test size; circuit
theorem fixed_bottom : Fixed F (bottom (F:=F)) := by unfold bottom split size start; circuit
theorem fixed_unit : Fixed F (unit (F:=F)) := by unfold unit start; circuit

theorem blank : ∃ z : Answer F, Fixed F (fun _ : Task F => z) := by
  have a : Fixed F (fun _ : Task F => (((0,0),(fun _ => 0),(fun _ _ => 0),fun _ => 0) : Data F)) :=
    ((Fixed.num 0).pair (.num 0)).pair ((Fixed.num 0).empty.pair
      ((Fixed.lit 0).empty.empty.pair (Fixed.lit 0).empty))
  have b := Fixed.num (F:=F) (X:=Task F) 0
  have c := Fixed.int (F:=F) (X:=Task F) 0
  have d := (a.pair c.empty).pair (c.pair (b.pair b.empty))
  have z := (d.pair (b.pair (Fixed.lit 0).empty.empty)).pair blank_cost.empty
  exact ⟨_,(z.pair b.empty).pair b⟩

theorem pay_leaf : Run.Bill F (Leaf (F:=F)) := by
  apply Run.Bill.uniform
  intro I a b t e
  have g : ∀ i, Journal.head (Bank.job (unit (a i))) (b i).1 (t i) := fun i => (e i).1
  have h₀ : Budget t := by
    intro i
    obtain ⟨_,_,_,_,_,u⟩ := g i
    exact u
  have x := Paid.input (F:=F) (a:=a) (T:=t)
  have y := (fixed_unit.paid a h₀).seq (Bank.pay_one.paid (fun i => (e i).1))
  have q : Fixed F (fun a : Task F => (a.1.1.2 (start a)).2.1) := by unfold start; circuit
  exact (y.pair (q.paid a h₀)).congr
    fun i => Prod.ext rfl (e i).2.symm

theorem pay_join : Run.Bill F (Join (F:=F)) := by
  apply Run.Bill.uniform
  intro I a b t e
  have h₀ : Budget t := fun i => (e i).2.2
  have x := Paid.input (F:=F) (a:=a) (T:=t)
  have z := x.fst.fst.snd.fst
  have m := (z.fst.fst.fst.fst.fst.fst.pair
    (x.fst.snd.fst.snd.pair x.snd.fst.snd)).seq
      (Journal.pay_meet _ h₀ (fun i => (e i).2.1))
  have q : Fixed F (fun a : (Task F × Answer F) × Answer F => a.1.2.2+a.2.2) := by circuit
  exact ((x.snd.fst.fst.pair m).pair (q.paid _ h₀)).congr (fun i => (e i).1.symm)


end NR15.Chain
