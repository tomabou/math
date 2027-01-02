import NR53.RelayBillCost

/-! The program branches on the physical operation tag. An inactive branch does not consume the opposite-axis width or invoke the stack. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {a₁ : I → Job F} {w₁ : I → ℕ} {x₁ : X → Book} {q₁ : X → Order}

def dispatch (p : Scan F) (a : Job F) := serve p a.1 a.2.1 a.2.2

theorem branch_paid {j : ℕ} {b d : I → State} (ht : Budget T)
    (yes : Paid F (fun i : {i // tag (a₁ i).2.1 = j} => a₁ i)
      (fun i => b i) (fun i => T i))
    (no : Paid F a₁ d T) :
    Paid F a₁ (fun i => if tag (a₁ i).2.1 = j then b i else d i) T := by
  have l : Fixed F (fun a : Job F => decide (tag a.2.1 = j)) :=
    (Fixed.var (X:=Job F)).snd.fst.fst.fst.eq (Fixed.num j)
  apply (Paid.choose (b:=b) (d:=d) ht (l.paid a₁ ht)
    (yes.pull (fun i : {i // decide (tag (a₁ i).2.1 = j) = true} => ⟨i.val,of_decide_eq_true i.property⟩)) (no.pull Subtype.val)).congr
  intro i;simp

attribute [local irreducible] swingNow flipNow jumpNow quoteNow
theorem serve_paid (p : Scan F)
    (s : ∀ i, Sized (a₁ i).1.1)
    (w : ∀ i, Fits (a₁ i).1.1 (tariff (a₁ i).1.1 (w₁ i):ℝ)) :
    Paid F a₁ (fun i => dispatch p (a₁ i)) (fun i => fee p (a₁ i) (w₁ i)) := by
  have b : Budget (fun i => fee p (a₁ i) (w₁ i)) := fun i => fee_one ..
  unfold dispatch serve
  refine branch_paid b ((swing_paid p s w).pull Subtype.val) ?_
  refine branch_paid b ?_ ?_
  · exact flip_paid (a₁:=fun i : {i // tag (a₁ i).2.1 = 1} => a₁ i.val)
      (w₁:=fun i => w₁ i.val) p (fun i => s i.val) (fun i => w i.val) (fun i => i.property)
  · refine branch_paid b ?_ (quote_paid p s w)
    exact jump_paid (a₁:=fun i : {i // tag (a₁ i).2.1 = 2} => a₁ i.val)
      (w₁:=fun i => w₁ i.val) p (fun i => i.property)

end NR53.Alarm.Relay
