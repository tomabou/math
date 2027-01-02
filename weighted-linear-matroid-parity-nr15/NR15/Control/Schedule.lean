import NR15.Control.Phase

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Control


open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type} 
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
open NR15.Digit
open scoped symmDiff
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}
namespace Machine
variable (a : Machine F S X) {x : Loc F S}


def adapt (y : Arg X × ℕ × X) : Arg X :=
  (y.1.1,y.2.2,increment y.1.1 y.1.2.2 y.2.1)

theorem fixed_adapt (F X : Type) [Field F] [DecidableEq F] : Fixed F (adapt (X:=X)) := by
  have a := Fixed.var (F:=F) (X:=Arg X × ℕ × X)
  have b := a.fst.snd.snd
  have d := (Fixed.num 2).times b
  have e := (a.snd.fst.lt b).either (a.fst.fst.leN d)
  apply (a.fst.fst.pair (a.snd.snd.pair (e.branch (.num 0) d))).congr
  intro y
  simp [adapt,increment]

variable {J : Type} {w : J → Loc F S}

theorem pay_move (v : ∀ i, a.valid (w i)) (p : ∀ i, (w i).2.2 ≠ 0) :
    Paced F (fun i => a.display (w i)) (fun i => a.display (a.advance (w i)))
      (fun i => a.expense (w i)) (fun i => a.limit (w i).1) := by
  have y := a.paid (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2)
    (fun i => (v i).1) (fun i => Nat.pos_of_ne_zero (p i)) (fun i => (v i).2)
  have r := y.mono (U:=fun i => a.expense (w i)) (fun i => by rw [expense,ite_eq_right (p i)])
  have z := Paced.input (a:=fun i => a.display (w i)) (F:=F)
    (T:=fun i => a.expense (w i)) (Q:=fun i => a.limit (w i).1)
  refine ((z.pair (z.snd.seq r)).thenFixed (fixed_adapt F X)
    (fun i => a.one_expense (v i))).congr ?_
  intro i;rw [advance,ite_eq_right (p i)];rfl

theorem pay (v : ∀ i, a.valid (w i)) :
    Paced F (fun i => a.display (w i)) (fun i => a.display (a.advance (w i)))
      (fun i => a.expense (w i)) (fun i => a.limit (w i).1) := by
  have b : Budget (fun i => a.expense (w i)) := fun i => a.one_expense (v i)
  have z := Fixed.var (F:=F) (X:=Arg X)
  refine Paced.split (t:=fun i => decide ((w i).2.2 = 0)) b
    (Paced.input.thenFixed (z.snd.snd.eq (.num 0)) b) ?_ ?_
  · exact Paced.input.congr (fun i => by rw [advance,ite_eq_left (of_decide_eq_true i.property)])
  exact a.pay_move (w:=fun i : {i // decide ((w i).2.2 = 0) ≠ true} => w i.val) (fun i => v i.val)
    (fun i => fun h => i.property (decide_eq_true h))

def schedule : Loop F (Loc F S) (Arg X) where
  encode := a.display
  level x := a.limit x.1
  ok := a.valid
  next := a.advance
  fee := a.expense
  one _ := a.one_expense
  stay _ := a.stay
  bounded x _ := by dsimp only [advance];split <;> exact le_rfl
  paid := a.pay (w:=fun i : {i // a.valid i} => i.val) (fun i => i.property)

end Machine
end NR15.Control
